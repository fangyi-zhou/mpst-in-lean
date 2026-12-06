import Mpst.Scoped.RecursiveProjection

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

/-- On recursion-free global types, atomic global steps correspond
exactly to rendezvous between their plain projections. -/
theorem projection_step_iff {action : Communication Role Label SortName}
    {global : Scoped.Global Role Label SortName 0}
    {initial after : Role → Scoped.Local Role Label SortName 0}
    (finite : global.recursionFree)
    (projected : ∀ role, project role global = some (initial role)) :
    Local.ConfigStep action initial after ↔
      ∃ next, Step action global next ∧ ∀ role, project role next = some (after role) :=
  projectRecursive_step_iff finite projected

end Mpst.Scoped.Global
