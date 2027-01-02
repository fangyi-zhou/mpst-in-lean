import Mpst.Scoped.Characteristic.Peer

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type} [DecidableEq Label]

local notation "L" => Scoped.Local (Fin n) Label SortName
local notation "Alts" => Branches (Direction × Fin n) Label SortName

private theorem relayLocal_checks (role : Fin n) (channels : List (Channel (Fin n))) (label : Label) (next : L depth) :
    (relayLocal role channels label next).guarded = next.guarded ∧
    (relayLocal role channels label next).distinctLabels = next.distinctLabels ∧
    (peersDistinct role next → peersDistinct role (relayLocal role channels label next)) := by
  induction channels with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons channel rest ih =>
    obtain ⟨guarded, distinct, other⟩ := ih
    by_cases sender : role = channel.sender
    · have apart : role ≠ channel.receiver := sender.symm ▸ channel.distinct
      exact ⟨by simpa [relayLocal, sender, Term.guarded, Term.guardedFrom, Branches.guardedContinuations] using guarded,
        by simpa [relayLocal, sender, Term.distinctLabels, Branches.distinctAlternatives, Branches.labels] using distinct,
        fun valid => by rw [relayLocal, ite_eq_left sender]; exact ⟨apart, other valid, trivial⟩⟩
    · by_cases receiver : role = channel.receiver
      · simp only [relayLocal, ite_eq_right sender, ite_eq_left receiver]
        exact ⟨by simpa [Term.guarded, Term.guardedFrom, Branches.guardedContinuations] using guarded,
          by simpa [Term.distinctLabels, Branches.distinctAlternatives, Branches.labels] using distinct,
          fun valid => ⟨sender, other valid, trivial⟩⟩
      · simpa [relayLocal, sender, receiver] using ⟨guarded, distinct, other⟩

private theorem roleChoice_distinct {hole role active : Fin n} {direction side : Direction} {other : Fin n}
    {keep : Bool} {remaining : List (Channel (Fin n))} (outside : role ≠ hole)
    (planned : characteristicPeerChoice hole role active direction = some ((side, other), keep, remaining))
    (label : Label) : role ≠ other := by
  by_cases atActive : role = active
  · simp only [characteristicPeerChoice, ite_eq_right outside, ite_eq_left atActive,
      Option.some.injEq, Prod.mk.injEq] at planned
    obtain ⟨⟨_, rfl⟩, _, _⟩ := planned
    exact outside
  · cases front : relayFront role (relayRing hole active) with
    | none => simp [characteristicPeerChoice, outside, atActive, front] at planned
    | some choice =>
      obtain ⟨⟨dir, peer⟩, rest⟩ := choice
      simp [characteristicPeerChoice, outside, atActive, front] at planned
      obtain ⟨⟨rfl, rfl⟩, _, rfl⟩ := planned
      let next : Scoped.Local (Fin n) Label Unit 0 := .end
      have safe := (relayLocal_checks role (relayRing hole active) label next).2.2 (by trivial)
      rw [relayLocal_front front label next] at safe
      exact safe.1

mutual
  private theorem characteristicPeer_checks (hole role : Fin n) (outside : role ≠ hole) :
      ∀ {depth : Nat} {type endpoint : L depth},
      characteristicPeer hole role type = some endpoint →
      (∀ flags, endpoint.guardedFrom flags = type.guardedFrom flags) ∧
        endpoint.distinctLabels = type.distinctLabels ∧ peersDistinct role endpoint
    | _, .end, _, built => by
      simp [characteristicPeer] at built
      subst_vars
      exact ⟨fun _ => rfl, rfl, trivial⟩
    | _, .var _, _, built => by
      simp [characteristicPeer] at built
      subst_vars
      exact ⟨fun _ => rfl, rfl, trivial⟩
    | _, .mu body, _, built => by
      cases seen : characteristicPeer hole role body with
      | none => simp [characteristicPeer, seen] at built
      | some lowered =>
        simp [characteristicPeer, seen] at built
        subst_vars
        obtain ⟨guarded, distinct, different⟩ := characteristicPeer_checks hole role outside seen
        refine ⟨?_, distinct, different⟩
        intro flags
        show lowered.guardedFrom (Fin.cases false flags) = body.guardedFrom (Fin.cases false flags)
        exact guarded _
    | _, .branch (direction, peer) label sorts first rest, _, built => by
      cases plan : characteristicPeerChoice hole role peer direction with
      | none => simp [characteristicPeer, plan] at built
      | some choice =>
        obtain ⟨⟨localDir, other⟩, keep, remaining⟩ := choice
        cases fromFirst : characteristicPeer hole role first with
        | none => simp [characteristicPeer, plan, fromFirst] at built
        | some first' =>
          cases fromRest : characteristicPeerAlternatives hole role keep remaining rest with
          | none => simp [characteristicPeer, plan, fromFirst, fromRest] at built
          | some rest' =>
            simp [characteristicPeer, plan, fromFirst, fromRest] at built
            subst_vars
            obtain ⟨guarded, distinct, apart⟩ := characteristicPeer_checks hole role outside fromFirst
            obtain ⟨guardedRest, labels, distinctRest, apartRest⟩ :=
              characteristicPeerAlternatives_checks hole role outside keep remaining fromRest
            obtain ⟨relayGuarded, relayDistinct, relayApart⟩ := relayLocal_checks role remaining label first'
            refine ⟨?_, ?_, roleChoice_distinct outside plan label, relayApart apart, apartRest⟩
            · intro flags
              change ((relayLocal role remaining label first').guarded && rest'.guarded) =
                (first.guarded && rest.guarded)
              rw [relayGuarded, guardedRest, Term.guarded, guarded]
              rfl
            · simp [Term.distinctLabels, labels, relayDistinct, distinct, distinctRest]

  private theorem characteristicPeerAlternatives_checks (hole role : Fin n) (outside : role ≠ hole)
      (keep : Bool) (remaining : List (Channel (Fin n))) :
      ∀ {depth : Nat} {rest lowered : Alts depth},
      characteristicPeerAlternatives hole role keep remaining rest = some lowered →
      lowered.guarded = rest.guarded ∧ lowered.labels = rest.labels ∧
        lowered.distinctAlternatives = rest.distinctAlternatives ∧ alternativesPeersDistinct role lowered
    | _, .nil, _, built => by
      simp [characteristicPeerAlternatives] at built
      subst_vars
      exact ⟨rfl, rfl, rfl, trivial⟩
    | _, .cons label sorts first rest, _, built => by
      cases source : characteristicPeer hole role first with
      | none => simp [characteristicPeerAlternatives, source] at built
      | some first' =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeerAlternatives, source, tail] at built
        | some rest' =>
          simp [characteristicPeerAlternatives, source, tail] at built
          subst_vars
          obtain ⟨guarded, distinct, apart⟩ := characteristicPeer_checks hole role outside source
          obtain ⟨guardedRest, labels, distinctRest, apartRest⟩ :=
            characteristicPeerAlternatives_checks hole role outside keep remaining tail
          obtain ⟨relayGuarded, relayDistinct, relayApart⟩ := relayLocal_checks role remaining label first'
          refine ⟨?_, ?_, ?_, relayApart apart, apartRest⟩
          · rw [Branches.guarded_cons, Branches.guarded_cons, relayGuarded, guardedRest, Term.guarded, guarded]
            rfl
          · simp [Branches.labels, labels]
          · simp [Branches.distinctAlternatives, relayDistinct, distinct, distinctRest]
end

/-- Each characteristic endpoint is guarded, has unique labels, and
communicates with peers distinct from its own role. -/
theorem characteristicEndpoint_valid {hole role : Fin n} {source endpoint : L depth}
    (guarded : source.guarded) (distinct : source.distinctLabels) (peers : peersDistinct hole source)
    (projected : characteristicEndpoint hole role source = some endpoint) :
    endpoint.guarded ∧ endpoint.distinctLabels ∧ peersDistinct role endpoint := by
  by_cases atHole : role = hole
  · subst role
    simp [characteristicEndpoint] at projected
    subst endpoint
    exact ⟨guarded, distinct, peers⟩
  · have built : characteristicPeer hole role source = some endpoint := by
      simpa [characteristicEndpoint, atHole] using projected
    obtain ⟨sameGuarded, sameDistinct, different⟩ := characteristicPeer_checks hole role atHole built
    have same : endpoint.guarded = source.guarded := sameGuarded _
    exact ⟨same.symm ▸ guarded, sameDistinct.symm ▸ distinct, different⟩

end Mpst.Scoped.Global
