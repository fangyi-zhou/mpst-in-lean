import Mpst.Scoped.RecursiveProjection
import Mpst.Theory.Correspondence

namespace Mpst.Scoped.Global

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

/-- Project the acyclic plain-merge fragment into a scoped local type. -/
def projectFinite {depth : Nat} (role : Role) (global : Scoped.Global Role Label SortName depth) :
    Option (Scoped.Local Role Label SortName depth) :=
  if global.recursionFree then projectRecursive role global else none

/-- Project a scoped global type using plain merge and check guardedness. -/
def project {depth : Nat} (role : Role) (global : Scoped.Global Role Label SortName depth) :
    Option (Scoped.Local Role Label SortName depth) :=
  projectRecursive role global

/-- On recursion-free terms, scoped projection agrees with the original model. -/
theorem project_erase {depth : Nat} (role : Role)
    (global : Scoped.Global Role Label SortName depth) (finite : global.recursionFree) :
    (project role global).map Local.erase = Mpst.Global.project role (erase global) :=
  projectRecursive_finite_erase role global finite

/-- The executable projector establishes the asynchronous runtime relation. -/
theorem project_async {n : Nat} {role : Fin n} {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoint : Scoped.Local (Fin n) Label SortName 0} (success : project role global = some endpoint) :
    Async.Projects role (Async.initial global) endpoint :=
  projectRecursive_async success

/-- The acyclic synchronous correspondence applies to projected scoped endpoints. -/
theorem projection_step_iff {action : Communication Role Label SortName}
    {global : Scoped.Global Role Label SortName 0}
    {initial after : Role → Scoped.Local Role Label SortName 0}
    (finite : global.recursionFree)
    (projected : ∀ role, project role global = some (initial role)) :
    Mpst.Local.ConfigStep action (fun role => Local.erase (initial role))
        (fun role => Local.erase (after role)) ↔
      ∃ next, Mpst.Global.Step action (erase global) next ∧
        Mpst.Global.Projects next (fun role => Local.erase (after role)) := by
  apply Mpst.Global.projection_step_iff
  intro role
  rw [← project_erase role global finite, projected role]
  rfl

end Mpst.Scoped.Global
