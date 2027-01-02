import Mpst.CrashStop.Async.Correspondence.PendingForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {s t : Config n Label SortName}
  {e : Action n Label SortName} {r : Fin n}

theorem subject_live (stopped : ∀ i, s.endpoint i = none ↔ f i = true) (step : Step R e s t) :
    f (subject e) = false := by
  cases status : f (subject e) with
  | false => rfl
  | true =>
    have off := (stopped _).mpr status
    cases step <;> simp [subject] at off <;> grind

variable [DecidableEq Label] [DecidableEq SortName]

/-- Only the endpoint at r needs to implement this projection. -/
def Implements (s : Config n Label SortName) (r : Fin n) (g : Runtime n Label SortName 0) :=
  ∃ a b, s.endpoint r = some a ∧ project r g = some b ∧ Below a b

theorem Implements.retain (ok : Implements s r g) (keep : Retains r g h) : Implements s r h := by
  obtain ⟨a, b, live, old, sub⟩ := ok
  obtain ⟨u, next, le⟩ := keep b old
  refine ⟨a, u, live, next, ?_⟩
  rcases le with rfl | le
  · exact sub
  · exact widen_projection sub (project_unambiguous old) le

theorem Associated.implements (ok : Associated f g s) (live : f r = false) :
    Implements s r g := by
  obtain ⟨x, ex, sub⟩ := ok
  cases eq : x.endpoint r with
  | none => rw [(ex.stopped r).mp eq] at live; cases live
  | some b =>
    obtain ⟨a, actual, le⟩ := sub.actual eq
    exact ⟨a, b, actual, (ex.projection r live).trans eq, le⟩

theorem Associated.stopped (ok : Associated f g s) (i : Fin n) :
    s.endpoint i = none ↔ f i = true := by
  obtain ⟨_, ex, sub⟩ := ok
  exact Iff.trans ⟨sub.dead, sub.stopped⟩ (ex.stopped i)

theorem associate (stopped : ∀ i, s.endpoint i = none ↔ f i = true)
    (avail : Available s) (aligned : SelectedQueues f s.queue g)
    (endpoints : ∀ i, f i = false → Implements s i g) : Associated f g s := by
  let x : Config n Label SortName := ⟨fun i => if f i then none else project i g, s.queue⟩
  have off : ∀ i, x.endpoint i = none ↔ f i = true := by
    intro i
    cases status : f i with
    | true => simp [x, status]
    | false =>
      obtain ⟨_, _, _, pr, _⟩ := endpoints i status
      simp [x, status, pr]
  refine ⟨x, ⟨off, fun i live => by simp [x, live],
    fun d => (avail d).trans ((stopped _).trans (off _).symm), aligned⟩, ⟨?_, rfl⟩⟩
  intro i
  cases status : f i with
  | true =>
    rw [(off i).mpr status, (stopped i).mpr status]
    exact .none
  | false =>
    obtain ⟨a, b, eq, pr, sub⟩ := endpoints i status
    simp only [x, status, pr, eq, Bool.false_eq_true, ↓reduceIte]
    exact .some sub

/-- Inside a choice, the two principals may still be at their outer
    menus. Demanding full association with each branch would exclude them. -/
def ActorForward (R : Fin n → Prop) (f : Failed n) (e : Action n Label SortName)
    (g : Runtime n Label SortName 0) : Prop :=
  ∀ ⦃s t⦄, (∀ i, s.endpoint i = none ↔ f i = true) → Available s →
    SelectedQueues f s.queue g → Implements s (subject e) g → Step R e s t →
    ∃ h, Move .selectedOnly R f e g h ∧ SelectedQueues f t.queue h ∧ Implements t (subject e) h

theorem ActorForward.forward (actor : ActorForward R f e g) (ordinary : Ordinary e)
    (idle : ∀ h, Reduces R f e g h → ∀ r, f r = false → subject e ≠ r → Retains r g h) :
    Forward R f e g := by
  intro s t ok step
  have live := subject_live ok.stopped step
  obtain ⟨h, move, queues, next⟩ := actor ok.stopped ok.available ok.queues (ok.implements live) step
  have globalStep := Reduces.action ordinary live move
  refine ⟨h, globalStep, associate ?_ (step.available ok.available) queues ?_⟩
  · intro i
    by_cases eq : subject e = i
    · subst i
      obtain ⟨_, _, on, _⟩ := next
      simp [on, live]
    · rw [untouched_endpoint step ordinary eq, ok.stopped]
  · intro i on
    by_cases eq : subject e = i
    · subst i; exact next
    · unfold Implements
      rw [untouched_endpoint step ordinary eq]
      exact (ok.implements on).retain (idle h globalStep i on eq)

end Mpst.CrashStop.Async.Protocol.Committed
