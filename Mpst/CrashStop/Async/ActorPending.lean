import Mpst.CrashStop.Async.ReadyForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {s t : Config n Label SortName} {e : Action n Label SortName}
  {c : Scoped.Channel (Fin n)} {j : Nat} {l : Option Label} {sorts : List SortName}
  {g : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}

/-- Remove the outstanding FIFO head on both sides of a step. The
    temporary states keep their endpoints, including the blocked one. -/
private theorem under_head {m : Message Label SortName} {rest}
    (head : s.queue (channel c) = some (m :: rest))
    (step : Step R e s t) (ordinary : Ordinary e) (other : subject e ≠ c.receiver) :
    ∃ tail, t.queue (channel c) = some (m :: tail) ∧
      Step R e (s.write (channel c) (some rest)) (t.write (channel c) (some tail)) := by
  cases step with
  | crash => exact (ordinary _ rfl).elim
  | @detect _ d _ _ dead on empty read =>
    have ne : d ≠ channel c := by intro eq; subst d; exact other rfl
    exact ⟨rest, head, .detect dead on (by simp [Config.write, replaceAt, ne, empty]) read⟩
  | @recv _ d _ z tail msg on queue pick =>
    have ne : d ≠ channel c := by intro eq; subst d; exact other rfl
    refine ⟨rest, by simp [Config.write, Config.advance, replaceAt, ne.symm, head], ?_⟩
    have act := Step.recv (R := R) (s := s.write (channel c) (some rest))
      (m := msg) (c := d) (rest := tail) on (by simp [Config.write, replaceAt, ne, queue]) pick
    have eq : (((s.write (channel c) (some rest)).advance d.receiver z).write d (some tail)) =
        (((s.advance d.receiver z).write d (some tail)).write (channel c) (some rest)) := by
      unfold Config.write Config.advance
      congr 1
      funext i; simp [replaceAt]; grind
    rwa [eq] at act
  | @send _ d _ z msg on out =>
    let tail := if d = channel c then rest ++ [msg] else rest
    refine ⟨tail, ?_, ?_⟩
    · by_cases eq : d = channel c
      · subst d; simp [Config.write, Config.advance, replaceAt, tail, head]
      · simp [Config.write, Config.advance, replaceAt, tail, eq, Ne.symm eq, head]
    · let u := s.write (channel c) (some rest)
      have act := Step.send (R := R) (s := u) (m := msg) (c := d) on out
      have eq : (u.advance d.sender z).write d ((u.queue d).map (· ++ [msg])) =
          ((s.advance d.sender z).write d ((s.queue d).map (· ++ [msg]))).write (channel c) (some tail) := by
        unfold u Config.write Config.advance
        congr 1
        funext i
        by_cases same : d = channel c
        · subst d; by_cases h : i = channel c <;> simp [replaceAt, tail, h]
        · simp [replaceAt, tail, same]; grind
      rwa [eq] at act

private theorem under_signal (dead : s.endpoint c.sender = none)
    (step : Step R e s t) (ordinary : Ordinary e) (other : subject e ≠ c.receiver) :
    t.queue (channel c) = s.queue (channel c) := by
  cases step with
  | crash => exact (ordinary _ rfl).elim
  | detect => rfl
  | @send _ d _ _ _ live =>
    have ne : channel c ≠ d := by
      intro eq; subst d
      change s.endpoint c.sender = some _ at live
      rw [dead] at live; cases live
    simp [Config.write, Config.advance, replaceAt, ne]
  | @recv _ d =>
    have ne : channel c ≠ d := by intro eq; subst d; exact other rfl
    simp [Config.write, Config.advance, replaceAt, ne]

variable [DecidableEq Label] [DecidableEq SortName]

local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts g gs

/-- Unlike full association, matching the actor alone does not require
    any projection of the blocked receiver. This rule therefore composes
    inside the all-branches premise of an enclosing ready choice. -/
theorem actor_pending (ordinary : Ordinary e) (other : subject e ≠ c.receiver)
    (marked : Marked f c j (.cons l sorts g gs))
    (branch : ∀ k args u, Scoped.Async.At k args u j (.cons l sorts g gs) →
      ActorForward R f e u) :
    ActorForward R f e P := by
  intro s t stopped avail aligned actor step
  have active : f (subject e) = false := by
    obtain ⟨_, _, live, _⟩ := actor
    cases status : f (subject e) with
    | false => rfl
    | true => rw [(stopped _).mpr status] at live; cases live
  cases aligned with
  | detect pos empty tail =>
    have inner := actor
    unfold Implements at inner
    rw [pending_eq other pos] at inner
    obtain ⟨_, move, queues, next⟩ := branch _ _ _ pos stopped avail tail inner step
    obtain ⟨_, _, lifted, index⟩ := lift_pending pos ordinary other (.action ordinary active move)
    have dead := (stopped _).mpr (marked _ pos)
    cases lifted with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ act =>
      refine ⟨_, act, .detect index ((under_signal dead step ordinary other).trans empty) queues, ?_⟩
      unfold Implements
      rw [pending_eq other index]
      exact next
  | data pos head tail =>
    obtain ⟨last, out, inner⟩ := under_head head step ordinary other
    have available : ∀ rest, Available (s.write (channel c) (some rest)) := by
      intro rest d
      by_cases eq : d = channel c
      · subst d; simp [Config.write, replaceAt, ← avail (channel c), head]
      · simpa [Config.write, replaceAt, eq] using avail d
    unfold Implements at actor
    rw [pending_eq other pos] at actor
    obtain ⟨_, move, queues, next⟩ := branch _ _ _ pos (s := s.write (channel c) (some _))
      stopped (available _) tail actor inner
    obtain ⟨_, _, lifted, index⟩ := lift_pending pos ordinary other (.action ordinary active move)
    cases lifted with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ act =>
      refine ⟨_, act, .data index out queues, ?_⟩
      unfold Implements
      rw [pending_eq other index]
      exact next

end Mpst.CrashStop.Async.Protocol.Committed
