import Mpst.Scoped.CharacteristicPeer
import Mpst.Scoped.LocalHead

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "A" => Communication (Fin n) Label SortName

/-- A communication as seen by one of its participants. -/
abbrev LocalAction (Role Label SortName : Type) := Direction × Role × Label × List SortName

def localStep (action : LocalAction (Fin n) Label SortName) (before after : L) : Prop :=
  Scoped.Local.Step action.1 action.2.1 action.2.2.1 action.2.2.2 before after

def atRole (role : Fin n) (action : A) : Option (LocalAction (Fin n) Label SortName) :=
  if role = action.sender then some (.send, action.receiver, action.label, action.payloads)
  else if role = action.receiver then some (.receive, action.sender, action.label, action.payloads)
  else none

def traceAt (role : Fin n) (trace : List A) : List (LocalAction (Fin n) Label SortName) :=
  trace.filterMap (atRole role)

def roundTrace (hole : Fin n) (direction : Direction) (peer : Fin n) (distinct : hole ≠ peer)
    (label : Label) (sorts : List SortName) : List A :=
  characteristicAction hole direction peer distinct label sorts :: (relayRing hole peer).map (relayMessage label)

theorem relayLocal_run (role : Fin n) (channels : List (Channel (Fin n))) (label : Label) (next : L) :
    Run localStep (traceAt role (channels.map (relayMessage label))) (relayLocal role channels label next) next := by
  induction channels with
  | nil => exact .empty
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage, ite_eq_left sender,
        relayLocal]
      exact .cons .selectHead ih
    · by_cases receiver : role = channel.receiver
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_left receiver, relayLocal]
        exact .cons .selectHead ih
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_right receiver, relayLocal]
        exact ih

private theorem relay_trace_front {role : Fin n} {channels remaining : List (Channel (Fin n))}
    {direction : Direction} {peer : Fin n}
    (front : relayFront role channels = some ((direction, peer), remaining)) (label : Label) :
    traceAt role (channels.map (relayMessage (SortName := SortName) label)) =
      (direction, peer, label, []) :: traceAt role (remaining.map (relayMessage label)) := by
  induction channels with
  | nil => cases front
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayFront, ite_eq_left sender, Option.some.injEq, Prod.mk.injEq] at front
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
      simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage, ite_eq_left sender]
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
        simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_left receiver]
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_right receiver]
        exact ih (by simpa [relayFront, sender, receiver] using front)

private theorem relay_trace_hidden {role : Fin n} {channels : List (Channel (Fin n))}
    (outside : ∀ channel ∈ channels, role ≠ channel.sender ∧ role ≠ channel.receiver) (label : Label) :
    traceAt role (channels.map (relayMessage (SortName := SortName) label)) = [] := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    have here := outside channel List.mem_cons_self
    simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
      ite_eq_right here.1, ite_eq_right here.2]
    exact ih (fun later member => outside later (List.mem_cons_of_mem _ member))

private theorem active_at_hole {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    atRole hole (characteristicAction hole direction peer distinct label sorts) =
      some (direction, peer, label, sorts) := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, distinct]

private theorem active_at_peer {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    atRole peer (characteristicAction hole direction peer distinct label sorts) =
      some (opposite direction, hole, label, sorts) := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, opposite, distinct.symm]

private theorem passive_at_choice {hole role peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} (notHole : role ≠ hole) (notPeer : role ≠ peer) :
    atRole role (characteristicAction hole direction peer distinct label sorts) = none := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, notHole, notPeer]

/-- The hole performs only the leading communication of the round. -/
theorem traceAt_round_hole {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    traceAt hole (roundTrace hole direction peer distinct label sorts) = [(direction, peer, label, sorts)] := by
  have hidden : traceAt hole ((relayRing hole peer).map (relayMessage (SortName := SortName) label)) = [] :=
    relay_trace_hidden (fun _ member =>
      let away := relayRing_avoids distinct.symm member
      ⟨away.1.symm, away.2.symm⟩) label
  change ((characteristicAction hole direction peer distinct label sorts ::
    (relayRing hole peer).map (relayMessage label)).filterMap (atRole hole)) = _
  rw [List.filterMap_cons, active_at_hole]
  change (direction, peer, label, sorts) :: traceAt hole ((relayRing hole peer).map (relayMessage label)) = _
  rw [hidden]

private theorem trace_round_of_plan {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    (planned : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    traceAt role (roundTrace hole direction peer distinct label sorts) =
      (guard.1, guard.2, label, characteristicPeerPayload keep sorts) ::
        traceAt role (remaining.map (relayMessage label)) := by
  by_cases atHole : role = hole
  · subst role
    simp only [characteristicPeerChoice] at planned
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
    simp only [roundTrace, traceAt, List.filterMap_cons, active_at_hole, characteristicPeerPayload, ite_true]
  · by_cases active : role = peer
    · subst role
      simp only [characteristicPeerChoice, ite_eq_right atHole] at planned
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
      simp only [roundTrace, traceAt, List.filterMap_cons, active_at_peer, characteristicPeerPayload, ite_true]
    · obtain ⟨sender, suffix, shown⟩ := relayRing_first_receive atHole active
      simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_right active, shown, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at planned
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
      have skip := passive_at_choice (distinct := distinct) (direction := direction)
        (label := label) (sorts := sorts) atHole active
      simpa only [roundTrace, traceAt, List.filterMap_cons, skip, characteristicPeerPayload, Bool.false_eq_true,
        ite_false] using relay_trace_front (SortName := SortName) shown label

private theorem trace_round_nonempty {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName} :
    traceAt role (roundTrace hole direction peer distinct label sorts) ≠ [] := by
  have accepted : ∃ plan, characteristicPeerChoice hole role peer direction = some plan := by
    by_cases atHole : role = hole
    · exact ⟨((direction, peer), true, relayRing hole peer), by
        simp only [characteristicPeerChoice, ite_eq_left atHole]⟩
    · by_cases active : role = peer
      · exact ⟨((opposite direction, hole), true, relayRing hole peer), by
          simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_left active]⟩
      · obtain ⟨sender, suffix, shown⟩ := relayRing_first_receive atHole active
        exact ⟨((.receive, sender), false, suffix), by
          simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_right active, shown, Option.map_some]⟩
  obtain ⟨⟨guard, keep, remaining⟩, planned⟩ := accepted
  rw [trace_round_of_plan planned]
  exact List.cons_ne_nil _ _

local notation "Alts" => Branches (Direction × Fin n) Label SortName 0

private theorem projected_selection {hole role : Fin n} {keep : Bool}
    {remaining : List (Channel (Fin n))} {label : Label} {sorts : List SortName}
    {after : L} {rest endpoints : Alts}
    (selected : Branches.Selects label sorts after rest)
    (encoded : characteristicPeerAlternatives hole role keep remaining rest = some endpoints) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Branches.Selects label (characteristicPeerPayload keep sorts) (relayLocal role remaining label target) endpoints := by
  induction selected generalizing endpoints with
  | here =>
    rename_i rest
    cases projected : characteristicPeer hole role after with
    | none => simp [characteristicPeerAlternatives, projected] at encoded
    | some target =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, projected, tail] at encoded
      | some alternatives =>
        simp [characteristicPeerAlternatives, projected, tail] at encoded
        subst endpoints
        exact ⟨target, rfl, .here⟩
  | there selected ih =>
    rename_i rest other payload first
    cases projected : characteristicPeer hole role first with
    | none => simp [characteristicPeerAlternatives, projected] at encoded
    | some endpoint =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, projected, tail] at encoded
      | some alternatives =>
        simp [characteristicPeerAlternatives, projected, tail] at encoded
        subst endpoints
        obtain ⟨target, built, chosen⟩ := ih tail
        exact ⟨target, built, .there chosen⟩

private theorem characteristicPeer_head_round {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName} {source after endpoint : L}
    (move : Scoped.Local.HeadStep direction peer label sorts source after)
    (projected : characteristicPeer hole role source = some endpoint) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Run localStep (traceAt role (roundTrace hole direction peer distinct label sorts)) endpoint target := by
  cases move with
  | @select next first payload before rest chose =>
    cases plan : characteristicPeerChoice hole role peer direction with
    | none => simp [characteristicPeer, plan] at projected
    | some planned =>
      obtain ⟨guard, keep, remaining⟩ := planned
      cases head : characteristicPeer hole role before with
      | none => simp [characteristicPeer, plan, head] at projected
      | some firstEndpoint =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeer, plan, head, tail] at projected
        | some restEndpoints =>
          simp [characteristicPeer, plan, head, tail] at projected
          subst endpoint
          have all : characteristicPeerAlternatives hole role keep remaining (.cons first payload before rest) =
              some (.cons first (characteristicPeerPayload keep payload)
                (relayLocal role remaining first firstEndpoint) restEndpoints) := by
            simp [characteristicPeerAlternatives, head, tail]
          obtain ⟨target, targetProjection, selection⟩ := projected_selection chose all
          rcases guard with ⟨action, actor⟩
          refine ⟨target, targetProjection, ?_⟩
          rw [trace_round_of_plan plan]
          exact .cons (Scoped.Local.HeadStep.step (.select selection)) (relayLocal_run role remaining label target)

/-- The projection of an entire characteristic round consumes exactly the
expected actions at this role and leaves the projection of the original
local continuation. -/
theorem characteristicPeer_round {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName} {source after endpoint : L}
    (move : Scoped.Local.Step direction peer label sorts source after)
    (projected : characteristicPeer hole role source = some endpoint) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Run localStep (traceAt role (roundTrace hole direction peer distinct label sorts)) endpoint target := by
  obtain ⟨_, visible, action⟩ := move.exposes
  clear move
  induction visible generalizing endpoint with
  | «end» | branch => exact characteristicPeer_head_round action projected
  | @unfold _ body _ ih =>
    cases bodyProjection : characteristicPeer hole role body with
    | none => simp [characteristicPeer, bodyProjection] at projected
    | some inner =>
      simp [characteristicPeer, bodyProjection] at projected
      subst endpoint
      obtain ⟨target, targetProjection, run⟩ :=
        ih (characteristicPeer_unfold hole role bodyProjection) action
      refine ⟨target, targetProjection, ?_⟩
      have nonempty : traceAt role (roundTrace hole direction peer distinct label sorts) ≠ [] :=
        trace_round_nonempty
      generalize traceEq : traceAt role (roundTrace hole direction peer distinct label sorts) = actions at run ⊢
      cases run with
      | empty => exact (nonempty traceEq).elim
      | cons first more => exact .cons (.unfold first) more

end Mpst.Scoped.Global
