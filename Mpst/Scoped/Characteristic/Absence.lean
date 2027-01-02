import Mpst.Scoped.Characteristic.Boundary

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName
local notation "Alts" => Branches (Direction × Fin n) Label SortName

private theorem relayFront_tail_subset {role : Fin n} {channels remaining : List (Channel (Fin n))}
    {guard : Direction × Fin n}
    (front : relayFront role channels = some (guard, remaining)) :
    ∀ channel ∈ remaining, channel ∈ channels := by
  induction channels with
  | nil => cases front
  | cons head tail ih =>
    by_cases sender : role = head.sender
    · simp only [relayFront, ite_eq_left sender, Option.some.injEq, Prod.mk.injEq] at front
      obtain ⟨rfl, rfl⟩ := front
      exact fun channel member => List.mem_cons_of_mem _ member
    · by_cases receiver : role = head.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨rfl, rfl⟩ := front
        exact fun channel member => List.mem_cons_of_mem _ member
      · have rest : relayFront role tail = some (guard, remaining) := by
          simpa only [relayFront, ite_eq_right sender, ite_eq_right receiver] using front
        exact fun channel member => List.mem_cons_of_mem _ (ih rest channel member)

private theorem relayLocal_avoids {hole role : Fin n} {direction : Direction} {next : L depth}
    {channels : List (Channel (Fin n))} (label : Label)
    (away : ∀ channel ∈ channels, channel.sender ≠ hole ∧ channel.receiver ≠ hole)
    (safe : next.AllGuards (· ≠ (direction, hole))) :
    (relayLocal role channels label next).AllGuards (· ≠ (direction, hole)) := by
  induction channels with
  | nil => exact safe
  | cons channel rest ih =>
    have keeps := ih (fun c member => away c (List.mem_cons_of_mem _ member))
    obtain ⟨sender, receiver⟩ := away channel List.mem_cons_self
    by_cases fromRole : role = channel.sender
    · rw [relayLocal, ite_eq_left fromRole]
      exact ⟨fun eq => receiver (congrArg Prod.snd eq), keeps, trivial⟩
    · by_cases toRole : role = channel.receiver
      · rw [relayLocal, ite_eq_right fromRole, ite_eq_left toRole]
        exact ⟨fun eq => sender (congrArg Prod.snd eq), keeps, trivial⟩
      · simpa [relayLocal, fromRole, toRole] using keeps

private theorem opposite_twice (direction : Direction) : opposite (opposite direction) = direction := by
  cases direction <;> rfl

private theorem characteristic_choice_avoids {hole role active : Fin n}
    {direction forbidden : Direction} {guard : Direction × Fin n} {keep : Bool}
    {remaining : List (Channel (Fin n))}
    (outside : role ≠ hole) (activeOutside : active ≠ hole)
    (absent : (direction, active) ≠ (forbidden, role))
    (planned : characteristicPeerChoice hole role active direction = some (guard, keep, remaining)) :
    guard ≠ (opposite forbidden, hole) ∧
      ∀ channel ∈ remaining, channel.sender ≠ hole ∧ channel.receiver ≠ hole := by
  by_cases activeRole : role = active
  · subst active
    simp only [characteristicPeerChoice, ite_eq_right outside, ite_true, Option.some.injEq, Prod.mk.injEq] at planned
    obtain ⟨rfl, _, rfl⟩ := planned
    refine ⟨?_, fun channel member => relayRing_avoids activeOutside member⟩
    intro equal
    have same := congrArg (fun g : Direction × Fin n => opposite g.1) equal
    have directions : direction = forbidden := by simpa only [opposite_twice] using same
    exact absent (Prod.ext directions rfl)
  · obtain ⟨sender, rest, front⟩ := relayRing_first_receive outside activeRole
    simp [characteristicPeerChoice, outside, activeRole, front] at planned
    obtain ⟨rfl, _, rfl⟩ := planned
    exact ⟨fun eq => relayRing_sender_away activeOutside front (congrArg Prod.snd eq),
      fun channel member => relayRing_avoids activeOutside (relayFront_tail_subset front channel member)⟩

mutual
  /-- If the tester never uses an action with a peer, that peer never
  performs the dual action with the hole. Relays do not use the hole. -/
  theorem characteristicPeer_avoids {hole role : Fin n} (outside : role ≠ hole) (forbidden : Direction) :
      ∀ {depth : Nat} {source endpoint : L depth}, characteristicPeer hole role source = some endpoint →
        peersDistinct hole source → source.AllGuards (· ≠ (forbidden, role)) →
        endpoint.AllGuards (· ≠ (opposite forbidden, hole))
    | _, .end, _, built, _, _ => by
      simp [characteristicPeer] at built
      subst_vars
      trivial
    | _, .var _, _, built, _, _ => by
      simp [characteristicPeer] at built
      subst_vars
      trivial
    | _, .mu body, _, built, valid, absent => by
      cases inner : characteristicPeer hole role body with
      | none => simp [characteristicPeer, inner] at built
      | some resume =>
        simp [characteristicPeer, inner] at built
        subst_vars
        exact characteristicPeer_avoids outside forbidden (source := body) (endpoint := resume) inner valid absent
    | _, .branch (direction, active) label sorts first rest, _, built, valid, absent => by
      cases plan : characteristicPeerChoice hole role active direction with
      | none => simp [characteristicPeer, plan] at built
      | some choice =>
        obtain ⟨guard, keep, remaining⟩ := choice
        cases head : characteristicPeer hole role first with
        | none => simp [characteristicPeer, plan, head] at built
        | some next =>
          cases tail : characteristicPeerAlternatives hole role keep remaining rest with
          | none => simp [characteristicPeer, plan, head, tail] at built
          | some more =>
            simp [characteristicPeer, plan, head, tail] at built
            subst_vars
            obtain ⟨allowed, channels⟩ := characteristic_choice_avoids outside (Ne.symm valid.1) absent.1 plan
            exact ⟨allowed, relayLocal_avoids label channels
              (characteristicPeer_avoids outside forbidden head valid.2.1 absent.2.1),
              characteristicPeerAlternatives_avoids outside forbidden channels tail valid.2.2 absent.2.2⟩

  private theorem characteristicPeerAlternatives_avoids {hole role : Fin n} (outside : role ≠ hole)
      (forbidden : Direction) {keep : Bool} {remaining : List (Channel (Fin n))}
      (away : ∀ channel ∈ remaining, channel.sender ≠ hole ∧ channel.receiver ≠ hole) :
      ∀ {depth : Nat} {source lowered : Alts depth},
        characteristicPeerAlternatives hole role keep remaining source = some lowered →
        alternativesPeersDistinct hole source → source.AllGuards (· ≠ (forbidden, role)) →
        lowered.AllGuards (· ≠ (opposite forbidden, hole))
    | _, .nil, _, built, _, _ => by
      simp [characteristicPeerAlternatives] at built
      subst_vars
      trivial
    | _, .cons label sorts first rest, _, built, valid, absent => by
      cases head : characteristicPeer hole role first with
      | none => simp [characteristicPeerAlternatives, head] at built
      | some next =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeerAlternatives, head, tail] at built
        | some more =>
          simp [characteristicPeerAlternatives, head, tail] at built
          subst_vars
          exact ⟨relayLocal_avoids label away
            (characteristicPeer_avoids outside forbidden head valid.1 absent.1),
            characteristicPeerAlternatives_avoids outside forbidden away tail valid.2 absent.2⟩
end

end Mpst.Scoped.Global
