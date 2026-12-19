import Mpst.CrashStop.Async.SenderMatch

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {f : Failed n}
  {g : Runtime n Label SortName 0} {s : Config n Label SortName}
  {a b u : Local n Label SortName}

theorem widen_projection (rel : Below a b) (valid : Scoped.Local.Unambiguous b)
    (le : Scoped.Local.SyncSubtype b u) : Below a u := by
  induction rel with
  | unfold _ ih => exact .unfold (ih valid le)
  | base sub =>
    rcases sub with rfl | ⟨h, unique⟩
    · exact .base (.inr ⟨le, valid⟩)
    · exact .base (.inr ⟨h.trans Scoped.Local.observes_functional le, unique⟩)

variable [DecidableEq Label] [DecidableEq SortName]
  {body : Runtime n Label SortName 1}

/-- Conditions on the global term alone. Opening a binder may change the
    syntax of an endpoint. Each old live projection must still implement
    the new one, and opening must not demand any data in an empty FIFO. -/
structure Opens (f : Failed n) (body : Runtime n Label SortName 1) : Prop where
  endpoints : ∀ r, f r = false → ∀ a, project r (.mu body) = some a →
    ∃ b, project r (Scoped.Term.unfold body) = some b ∧ (a = b ∨ Scoped.Local.SyncSubtype a b)
  queues : ∀ q, EmptyLive f q → SelectedQueues f q (Scoped.Term.unfold body)

theorem Associated.unfold (ok : Associated f (.mu body) s) (opens : Opens f body) :
    Associated f (Scoped.Term.unfold body) s := by
  obtain ⟨x, ex, sub⟩ := ok
  let y : Config n Label SortName :=
    ⟨fun r => if f r then none else project r (Scoped.Term.unfold body), x.queue⟩
  have changeAt : ∀ r, f r = false → ∃ a b, x.endpoint r = some a ∧ y.endpoint r = some b ∧
      (a = b ∨ Scoped.Local.SyncSubtype a b) := by
    intro r live
    cases eq : x.endpoint r with
    | none => rw [(ex.stopped _).mp eq] at live; cases live
    | some a =>
      obtain ⟨b, pr, le⟩ := opens.endpoints r live a ((ex.projection r live).trans eq)
      exact ⟨a, b, rfl, by simp [y, live, pr], le⟩
  have stopped : ∀ r, y.endpoint r = none ↔ f r = true := by
    intro r
    cases live : f r with
    | true => simp [y, live]
    | false =>
      obtain ⟨_, _, _, eq, _⟩ := changeAt r live
      simp [eq]
  refine ⟨y, ⟨stopped, fun r live => by simp [y, live],
    fun d => (ex.available d).trans ((ex.stopped _).trans (stopped _).symm), ?_⟩,
    ⟨?_, sub.queues⟩⟩
  · cases ex.aligned with | loop empty => exact opens.queues _ empty
  · intro r
    have rel := sub.endpoints r
    cases live : f r with
    | true =>
      rw [(stopped r).mpr live]
      rwa [(ex.stopped r).mpr live] at rel
    | false =>
      obtain ⟨a, b, eq, eq', le⟩ := changeAt r live
      rw [eq']
      rw [eq] at rel
      rcases le with rfl | le
      · exact rel
      · generalize s.endpoint r = v at *
        cases rel with
        | some h => exact .some (widen_projection h (project_unambiguous ((ex.projection r live).trans eq)) le)

/-- A finite derivation exposes a communicating head, possibly through
    multiple binders. No step of either transition system is a premise. -/
inductive ProductiveHead (f : Failed n) : Runtime n Label SortName 0 → Prop where
  | ready {c : Scoped.Channel (Fin n)} :
      f c.sender = false → PlainAway f c.receiver (.branch (.ready c) l args first gs) →
      ProductiveHead f (.branch (.ready c) l args first gs)
  | pending {c : Scoped.Channel (Fin n)} :
      Marked f c j (.cons l args first gs) → Plain c.receiver (.branch (.pending c j) l args first gs) →
      ProductiveHead f (.branch (.pending c j) l args first gs)
  | loop : Opens f bdy → ProductiveHead f (Scoped.Term.unfold bdy) → ProductiveHead f (.mu bdy)

/-- Existential direction of correspondence for productive heads. A
    narrowed implementation can choose a different data label. -/
theorem common_step (R : Fin n → Prop) (head : ProductiveHead f g) (ok : Associated f g s) :
    ∃ e h t, Ordinary e ∧ Reduces R f e g h ∧ Step R e s t ∧ Associated f h t := by
  induction head with
  | ready live plain =>
    obtain ⟨_, _, _, move, step, next⟩ := sender_progress R ok live plain
    refine ⟨_, _, _, ?_, move, step, next⟩
    intro r eq; cases eq
  | pending marked plain =>
    obtain ⟨_, _, _, matched, ordinary, _⟩ := receiver_correspondence R ok marked plain
    exact ⟨_, _, _, ordinary, matched.globalStep, matched.localStep, matched.residual⟩
  | loop opens _ ih =>
    obtain ⟨e, h, t, ordinary, move, step, next⟩ := ih (ok.unfold opens)
    cases move with
    | failure => exact (ordinary _ rfl).elim
    | action _ live action => exact ⟨e, h, t, ordinary, .action ordinary live (.unfold action), step, next⟩

theorem Exact.associated {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]
    {f : Failed n} {g : Runtime n Label SortName 0} {s : Config n Label SortName}
    (ex : Exact f g s) : Associated f g s := by
  refine ⟨s, ex, ⟨?_, rfl⟩⟩
  intro i
  cases s.endpoint i
  · exact .none
  · exact .some (.base (.inl rfl))

open Scoped.Local in
theorem implements_unfold {n : Nat} {Label SortName : Type} [DecidableEq Label]
    {body : Scoped.Local (Fin n) Label SortName 1}
    (guarded : (Scoped.Term.mu body).guarded) (unique : (Scoped.Term.mu body).distinctLabels) :
    SyncSubtype (.mu body) (Scoped.Term.unfold body) := by
  obtain ⟨inv, root, progress⟩ := validated_observations guarded unique
  have self : SyncSubtype (.mu body) (.mu body) := by
    apply SyncSub.refl (invariant := inv) _ root
    intro a valid
    obtain ⟨_, view, _, next⟩ := progress a valid
    exact ⟨_, view, next⟩
  obtain ⟨_, _, left, ⟨_, exposed, shape⟩, heads⟩ := self.heads
  rw [SyncSubtype, SyncSub.eq_1]
  cases exposed with
  | unfold inner => exact ⟨_, _, left, ⟨_, inner, shape⟩, heads⟩

end Mpst.CrashStop.Async.Protocol.Committed
