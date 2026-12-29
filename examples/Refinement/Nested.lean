import Mpst.Refinement

namespace Mpst.Refinement.Recursive.Example

abbrev R := Fin 4
def natTy {k} : Refinement (Fin k) := ⟨.int, .bool true⟩
def zero {k} : Arg k := some ⟨.int, .int 0⟩
def knows (r : R) := r == 0
def noneLive : Fin 0 → Bool := Fin.elim0

/-- The inner loop can either repeat or jump to the outer loop.
    Inside Bar the old outer parameter is three data binders away. -/
def inner : Global 4 Bool 3 2 :=
  .choice (m := 1) ⟨2, 3, by decide⟩ (fun i => i == 0) (fun _ => natTy)
    (fun i => if i = 0 then .call 1 (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)
      else .call 0 zero)

def outer : Global 4 Bool 1 1 :=
  .choice (m := 0) ⟨0, 1, by decide⟩ (fun _ => true) (fun _ => natTy)
    (fun _ => .loop (fun r => r == 2) natTy zero inner)

example : occurs 0 (push false (push false noneLive)) inner = false := by decide
example : occurs 0 (push false (push true noneLive)) inner = true := by decide
example (r : R) : occurs r noneLive (unfold knows natTy outer) =
    occurs r noneLive (.loop knows natTy zero outer) :=
  occurs_unfold r outer noneLive knows natTy zero

-- Instantiating t under the inner binder leaves the update in the
-- call site's scope. The new body gets its own parameter at index 0.
example : inst (lift (restart knows natTy outer)) (Fin.elim0 : Fin 0 → Fin 4)
    (.call (Fin.succ (0 : Fin 1)) (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)) =
    .loop knows natTy (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)
      (rename (Scoped.liftRenaming id) (Scoped.liftRenaming (Fin.succ : Fin 0 → Fin 1))
        (rename (Scoped.liftRenaming (Fin.elim0 : Fin 0 → Fin 4)) id outer)) := by rfl

-- B participates but cannot see the outer parameter or its updates.
example : candidate 1 noneLive noneLive (unfold knows natTy outer) =
    unfold false natTy (candidate 1 (push true noneLive) (push false noneLive) outer) :=
  candidate_unfold knows natTy outer (by decide)

-- A chooses with B. C learns which branch was taken from B's label.
def notify (i : Fin 2) : Global 4 (Fin 2) 2 1 :=
  .choice (m := 0) ⟨1, 2, by decide⟩ (fun _ => i) (fun _ => natTy) (fun _ => .call 0 zero)

def select (next : Fin 2 → Global 4 (Fin 2) 2 1) : Global 4 (Fin 2) 1 1 :=
  .choice ⟨0, 1, by decide⟩ id (fun _ => natTy) next

def atC : Local 4 (Fin 2) 1 1 :=
  .choice (m := 1) .sum id (fun _ => natTy) fun i =>
    .choice (m := 0) (.act .receive 1) (fun _ => i) (fun _ => natTy) (fun _ => .call 0 none)

theorem projectC : Projects 2 noneLive noneLive (.loop knows natTy zero (select notify))
    (.loop false natTy none atC) := by
  refine ⟨rfl, .loop (.choice (fun _ _ e => e) ?_ ?_)⟩
  · exact fun _ _ _ ne => .recv fun _ _ => ne
  · exact fun _ => .choice (by intro i u _; omega) (by simp) (fun _ => .call)

example : Projects 2 noneLive noneLive (unfold knows natTy (select notify))
    (unfold false natTy atC) :=
  Projects.unfolded (p := knows) projectC

def mixed (i : Fin 2) : Global 4 (Fin 2) 2 1 :=
  if i = 0 then notify i else .stop

example (l : Local 4 (Fin 2) 1 1) :
    ¬ Projects 2 (push true noneLive) (push false noneLive) (select mixed) l := by
  intro h
  exact Projects.no_mixed (next := mixed) h (by decide) 0 1 (by decide) (by decide)

end Mpst.Refinement.Recursive.Example
