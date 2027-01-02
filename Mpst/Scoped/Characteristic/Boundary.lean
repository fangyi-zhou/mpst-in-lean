import Mpst.Scoped.Characteristic.Peer
import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Global

open Scoped.Local (Alternative Head)

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "Alts" => Branches (Direction × Fin n) Label SortName 0

private theorem relayFront_receive_channel {role peer : Fin n}
    {channels remaining : List (Channel (Fin n))}
    (front : relayFront role channels = some ((.receive, peer), remaining)) :
    ∃ channel ∈ channels, channel.sender = peer ∧ channel.receiver = role := by
  induction channels with
  | nil => cases front
  | cons channel rest ih =>
    by_cases fromRole : role = channel.sender
    · simp only [relayFront, ite_eq_left fromRole] at front
      cases front
    · by_cases toRole : role = channel.receiver
      · simp only [relayFront, ite_eq_right fromRole, ite_eq_left toRole,
          Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨⟨_, rfl⟩, rfl⟩ := front
        exact ⟨channel, List.mem_cons_self, rfl, toRole.symm⟩
      · obtain ⟨found, present, same⟩ := ih (by simpa [relayFront, fromRole, toRole] using front)
        exact ⟨found, List.mem_cons_of_mem _ present, same⟩

theorem relayRing_sender_away {hole active role peer : Fin n} {remaining : List (Channel (Fin n))}
    (outside : active ≠ hole)
    (front : relayFront role (relayRing hole active) = some ((.receive, peer), remaining)) :
    peer ≠ hole := by
  obtain ⟨channel, present, rfl, _⟩ := relayFront_receive_channel front
  exact (relayRing_avoids outside present).1

private theorem characteristicPeer_exposes {hole role : Fin n} {type exposed endpoint : L}
    (observed : Scoped.Local.Exposes type exposed)
    (projected : characteristicPeer hole role type = some endpoint) :
    ∃ localHead, characteristicPeer hole role exposed = some localHead ∧
      Scoped.Local.Exposes endpoint localHead := by
  induction observed generalizing endpoint with
  | «end» =>
    simp [characteristicPeer] at projected
    subst endpoint
    exact ⟨_, rfl, .end⟩
  | branch =>
    refine ⟨_, projected, ?_⟩
    rename_i guard label sorts first rest
    rcases guard with ⟨direction, peer⟩
    cases plan : characteristicPeerChoice hole role peer direction with
    | none => simp [characteristicPeer, plan] at projected
    | some selected =>
      obtain ⟨guard, keep, remaining⟩ := selected
      cases firstEncoded : characteristicPeer hole role first with
      | none => simp [characteristicPeer, plan, firstEncoded] at projected
      | some resume =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeer, plan, firstEncoded, tail] at projected
        | some options =>
          simp [characteristicPeer, plan, firstEncoded, tail] at projected
          subst endpoint
          exact .branch
  | @unfold _ body _ ih =>
    cases rollout : characteristicPeer hole role body with
    | none => simp [characteristicPeer, rollout] at projected
    | some inner =>
      simp [characteristicPeer, rollout] at projected
      subst endpoint
      obtain ⟨_, encoded, exposed⟩ := ih (characteristicPeer_unfold hole role rollout)
      exact ⟨_, encoded, .unfold exposed⟩

theorem characteristicPeer_end_head {hole role : Fin n} {type endpoint : L}
    (observes : Scoped.Local.observes type .end)
    (projected : characteristicPeer hole role type = some endpoint) :
    Scoped.Local.observes endpoint .end := by
  obtain ⟨head, exposed, repr⟩ := observes
  cases head <;> simp [Scoped.Local.headView] at repr
  obtain ⟨_, atEnd, visible⟩ := characteristicPeer_exposes exposed projected
  simp [characteristicPeer] at atEnd
  subst_vars
  exact ⟨_, visible, rfl⟩

def signature {State : Type} (alternative : Alternative Label SortName State) :
    Label × List SortName := (alternative.label, alternative.sorts)

def relaySignature {State : Type} (keep : Bool) (alternative : Alternative Label SortName State) :
    Label × List SortName := (alternative.label, characteristicPeerPayload keep alternative.sorts)

private theorem characteristicPeer_alternative_signatures {hole role : Fin n}
    {keep : Bool} {remaining : List (Channel (Fin n))} :
    ∀ (source : Alts) {peerAlts : Alts},
      characteristicPeerAlternatives hole role keep remaining source = some peerAlts →
      peerAlts.alternatives.map signature = source.alternatives.map (relaySignature keep)
  | .nil, peerAlts, encoded => by
    simp [characteristicPeerAlternatives] at encoded
    subst peerAlts
    rfl
  | .cons label sorts first rest, peerAlts, encoded => by
    cases head : characteristicPeer hole role first with
    | none => simp [characteristicPeerAlternatives, head] at encoded
    | some resume =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, head, tail] at encoded
      | some options =>
        simp [characteristicPeerAlternatives, head, tail] at encoded
        subst peerAlts
        simp [Branches.alternatives, signature, relaySignature,
          characteristicPeer_alternative_signatures rest tail]

/-- At the start of a round, a peer has exactly the planned menu.
The active peer keeps the message signatures, and a waiting peer receives
only relay labels with empty payloads. -/
theorem characteristicPeer_choice_head {hole role peer : Fin n} {direction : Direction}
    {type endpoint : L} {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    (observed : Scoped.Local.observes type (.choice direction peer first rest))
    (projected : characteristicPeer hole role type = some endpoint)
    (plan : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    ∃ localFirst localRest,
      Scoped.Local.observes endpoint (.choice guard.1 guard.2 localFirst localRest) ∧
      (localFirst :: localRest).map signature = (first :: rest).map (relaySignature keep) := by
  obtain ⟨sourceHead, exposed, repr⟩ := observed
  obtain ⟨peerHead, shape, peerExposed⟩ := characteristicPeer_exposes exposed projected
  cases sourceHead with
  | «end» | mu => cases repr
  | var index => exact index.elim0
  | branch action label sorts next sources =>
    obtain ⟨dir, other⟩ := action
    cases repr
    cases head : characteristicPeer hole role next with
    | none => simp [characteristicPeer, plan, head] at shape
    | some resume =>
      cases tail : characteristicPeerAlternatives hole role keep remaining sources with
      | none => simp [characteristicPeer, plan, head, tail] at shape
      | some options =>
        simp [characteristicPeer, plan, head, tail] at shape
        subst peerHead
        obtain ⟨dir, other⟩ := guard
        refine ⟨⟨label, characteristicPeerPayload keep sorts, relayLocal role remaining label resume⟩,
          options.alternatives, ⟨_, peerExposed, rfl⟩, ?_⟩
        simp [signature, relaySignature, characteristicPeer_alternative_signatures sources tail]

private theorem characteristic_alternative_reflects
    {hole role : Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    {label : Label} {payload : List SortName} {after : L} {source lowered : Alts}
    (encoded : characteristicPeerAlternatives hole role keep remaining source = some lowered)
    (chosen : Branches.Selects label payload after lowered) :
    ∃ sorts next projected,
      Branches.Selects label sorts next source ∧
      payload = characteristicPeerPayload keep sorts ∧
      characteristicPeer hole role next = some projected ∧
      after = relayLocal role remaining label projected := by
  cases shape : source with
  | nil =>
    rw [shape] at encoded
    injection encoded with same
    subst lowered
    cases chosen
  | cons firstLabel firstSorts first rest =>
    rw [shape] at encoded
    cases firstBuilt : characteristicPeer hole role first with
    | none => simp [characteristicPeerAlternatives, firstBuilt] at encoded
    | some firstPeer =>
      cases restBuilt : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, firstBuilt, restBuilt] at encoded
      | some restPeer =>
        simp [characteristicPeerAlternatives, firstBuilt, restBuilt] at encoded
        subst lowered
        cases chosen with
        | here => exact ⟨_, _, firstPeer, .here, rfl, firstBuilt, rfl⟩
        | there matchRest =>
          obtain ⟨sorts, next, projected, picked, same, continues, relay⟩ :=
            characteristic_alternative_reflects restBuilt matchRest
          exact ⟨sorts, next, projected, .there picked, same, continues, relay⟩
termination_by sizeOf source
decreasing_by simp_wf; simp_all; omega

/-- A characteristic peer's first action in a round selects an actual
branch of the tester. The peer keeps that branch's label, adjusts its
payload by the round plan, and continues with the branch's relay. -/
theorem characteristicPeer_step_reflects_choice {hole role peer : Fin n}
    {direction : Direction} {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    {type endpoint after : L} {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    {label : Label} {payload : List SortName}
    (observed : Scoped.Local.observes type (.choice direction peer first rest))
    (projected : characteristicPeer hole role type = some endpoint)
    (plan : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining))
    (moves : Scoped.Local.Step guard.1 guard.2 label payload endpoint after) :
    ∃ sorts next lowered,
      Scoped.Local.Step direction peer label sorts type next ∧
      payload = characteristicPeerPayload keep sorts ∧
      characteristicPeer hole role next = some lowered ∧
      after = relayLocal role remaining label lowered := by
  obtain ⟨visible, exposed, view⟩ := observed
  obtain ⟨peerHead, shape, peerExposed⟩ := characteristicPeer_exposes exposed projected
  cases visible with
  | «end» | mu => cases view
  | var index => exact index.elim0
  | branch action firstLabel firstSorts firstNext alternatives =>
    obtain ⟨direction, peer⟩ := action
    cases view
    cases head : characteristicPeer hole role firstNext with
    | none => simp [characteristicPeer, plan, head] at shape
    | some resume =>
      cases tail : characteristicPeerAlternatives hole role keep remaining alternatives with
      | none => simp [characteristicPeer, plan, head, tail] at shape
      | some options =>
        simp [characteristicPeer, plan, head, tail] at shape
        subst peerHead
        have headStep := peerExposed.step_iff.mp moves
        obtain ⟨_, _, selected⟩ := headStep.choice_of_branch
        have full : characteristicPeerAlternatives hole role keep remaining
            (.cons firstLabel firstSorts firstNext alternatives) =
            some (.cons firstLabel (characteristicPeerPayload keep firstSorts)
              (relayLocal role remaining firstLabel resume) options) := by
          simp [characteristicPeerAlternatives, head, tail]
        obtain ⟨sorts, next, lowered, picked, same, continues, relay⟩ :=
          characteristic_alternative_reflects full selected
        exact ⟨sorts, next, lowered, exposed.step (.select picked), same, continues, relay⟩

/-- When the tester's labels are unique, its selected label determines
the same continuation for every characteristic peer that takes that
label at the round boundary, including peers with erased payloads. -/
theorem characteristicPeer_step_follows_choice {hole role peer : Fin n}
    {direction : Direction} {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    {type endpoint after next : L} {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    {label : Label} {payload sorts : List SortName}
    (observed : Scoped.Local.observes type (.choice direction peer first rest))
    (unique : ((first :: rest).map Alternative.label).Nodup)
    (chosen : Scoped.Local.Step direction peer label sorts type next)
    (projected : characteristicPeer hole role type = some endpoint)
    (plan : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining))
    (moves : Scoped.Local.Step guard.1 guard.2 label payload endpoint after) :
    ∃ lowered, payload = characteristicPeerPayload keep sorts ∧
      characteristicPeer hole role next = some lowered ∧ after = relayLocal role remaining label lowered := by
  obtain ⟨sorts', next', lowered, selected, signature, continues, relay⟩ :=
    characteristicPeer_step_reflects_choice observed projected plan moves
  obtain ⟨_, atChosen, choice⟩ := Scoped.Local.observes_step_iff.mpr chosen
  obtain ⟨_, atSelected, selection⟩ := Scoped.Local.observes_step_iff.mpr selected
  rw [Scoped.Local.observes_functional atChosen observed] at choice
  rw [Scoped.Local.observes_functional atSelected observed] at selection
  cases choice with
  | choose chosenBranch =>
    cases selection with
    | choose selectedBranch =>
      have same := Scoped.Local.Alternative.eq_of_label unique chosenBranch selectedBranch rfl
      obtain ⟨_, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj same
      exact ⟨lowered, signature, continues, relay⟩

end Mpst.Scoped.Global
