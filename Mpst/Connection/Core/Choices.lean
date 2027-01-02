import Mpst.Scoped.Syntax.Reduction

namespace Mpst.Connection.Choices
variable {α : Type}

abbrev Edge (α : Type) := α × Scoped.Term Unit α Empty 0

def edges : {d : Nat} → Scoped.Branches Unit α Empty d → List (α × Scoped.Term Unit α Empty d)
  | _, .nil => []
  | _, .cons p _ u us => (p,u) :: edges us

theorem mem_edges {d : Nat} {us : Scoped.Branches Unit α Empty d} {p u} :
    (p,u) ∈ edges us ↔ Scoped.Branches.Selects p [] u us := by
  induction us using edges.induct with
  | case1 => simp [edges]; intro h; cases h
  | case2 _ a args v vs ih =>
    have empty : args = [] := by cases args with | nil => rfl | cons e => exact nomatch e
    subst args
    simp only [edges, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | pos)
      · exact .here
      · exact .there pos
    · intro sel
      cases sel with
      | here => exact .inl ⟨rfl, rfl⟩
      | there h => exact .inr h

end Mpst.Connection.Choices
