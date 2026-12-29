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

-- B participates but cannot see the outer parameter or its updates.
example : candidate 1 noneLive noneLive (unfold knows natTy outer) =
    unfold false natTy (candidate 1 (push true noneLive) (push false noneLive) outer) :=
  candidate_unfold knows natTy outer (by decide)

end Mpst.Refinement.Recursive.Example
