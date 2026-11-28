import Mpst.Scoped.RecursiveProjection
import Mpst.Theory.Correspondence

namespace Mpst.Scoped.Global

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

local notation "G" => Mpst.Global Role Label SortName
local notation "L" => Mpst.Local Role Label SortName
local notation "GAlt" => Mpst.Global.Alternative Role Label SortName
local notation "LAlt" => Mpst.Local.Alternative Role Label SortName

mutual
  private theorem projection_reifies (role : Role) (depth : Nat) :
      ∀ (global : G) {localType : L}, Mpst.Global.project role global = some localType →
        (Local.reify depth localType).isSome
    | .end, localType, result => by
      change some Mpst.Local.end = some localType at result
      cases result
      rfl
    | .mu _, _, result | .var _, _, result => by cases result
    | .comm sender receiver distinct (label, sorts, next) rest, localType, result => by
      rw [Mpst.Global.project] at result
      by_cases labels : (((label, sorts, next) :: rest).map Prod.fst).Nodup
      · rw [ite_eq_right (not_not_intro labels), Mpst.Global.projectAlternative] at result
        cases head : Mpst.Global.project role next with
        | none => simp [head] at result
        | some localNext =>
          cases tail : Mpst.Global.projectAlternatives role rest with
          | none => simp [head, tail] at result
          | some localRest =>
            have headScoped := projection_reifies role depth next head
            have tailScoped := projections_reify role depth rest tail
            simp only [head, tail] at result
            change (if role = sender then some (.branch .send receiver (label, sorts, localNext) localRest)
              else if role = receiver then some (.branch .receive sender (label, sorts, localNext) localRest)
              else Mpst.Local.merge localNext (localRest.map (·.2.2))) = some localType at result
            obtain ⟨scopedHead, headScope⟩ := Option.isSome_iff_exists.mp headScoped
            obtain ⟨scopedRest, tailScope⟩ := Option.isSome_iff_exists.mp tailScoped
            by_cases sending : role = sender
            · rw [ite_eq_left sending, Option.some.injEq] at result
              subst localType
              simp [Local.reify, headScope, tailScope]
            by_cases receiving : role = receiver
            · rw [ite_eq_right sending, ite_eq_left receiving, Option.some.injEq] at result
              subst localType
              simp [Local.reify, headScope, tailScope]
            · rw [ite_eq_right sending, ite_eq_right receiving] at result
              exact (Mpst.Local.merge_eq_some.mp result).1.symm ▸ headScoped
      · rw [ite_eq_left labels] at result
        cases result

  private theorem projections_reify (role : Role) (depth : Nat) :
      ∀ (alts : List GAlt) {locals : List LAlt},
        Mpst.Global.projectAlternatives role alts = some locals →
        (Local.reifyBranches depth locals).isSome
    | [], locals, result => by
      change some [] = some locals at result
      cases result
      rfl
    | (label, sorts, next) :: rest, locals, result => by
      rw [Mpst.Global.projectAlternatives, Mpst.Global.projectAlternative] at result
      cases head : Mpst.Global.project role next with
      | none => simp [head] at result
      | some localNext =>
        cases tail : Mpst.Global.projectAlternatives role rest with
        | none => simp [head, tail] at result
        | some localRest =>
          simp only [head, tail] at result
          change some ((label, sorts, localNext) :: localRest) = some locals at result
          have same := Option.some.inj result
          subst locals
          obtain ⟨headType, headScope⟩ := Option.isSome_iff_exists.mp
            (projection_reifies role depth next head)
          obtain ⟨tailTypes, tailScope⟩ := Option.isSome_iff_exists.mp
            (projections_reify role depth rest tail)
          simp [Local.reifyBranches, headScope, tailScope]
end

/-- Project the existing acyclic plain-merge fragment into a scoped local type. -/
def projectFinite {depth : Nat} (role : Role) (global : Scoped.Global Role Label SortName depth) :
    Option (Scoped.Local Role Label SortName depth) := do
  let result ← Mpst.Global.project role (erase global)
  return (← Local.reify depth result).val

/-- Project a scoped global type using plain merge. The recursion-free case
uses the existing projection and the recursive case checks local guardedness. -/
def project {depth : Nat} (role : Role) (global : Scoped.Global Role Label SortName depth) :
    Option (Scoped.Local Role Label SortName depth) :=
  if global.recursionFree then projectFinite role global else projectRecursive role global

/-- On recursion-free terms, scoped projection agrees with the original model. -/
theorem project_erase {depth : Nat} (role : Role)
    (global : Scoped.Global Role Label SortName depth) (finite : global.recursionFree) :
    (project role global).map Local.erase = Mpst.Global.project role (erase global) := by
  simp only [project, ite_eq_left finite]
  cases result : Mpst.Global.project role (erase global) with
  | none => simp [projectFinite, result]
  | some localType =>
    obtain ⟨withScope, found⟩ := Option.isSome_iff_exists.mp
      (projection_reifies role depth (erase global) result)
    simp [projectFinite, result, found, withScope.property]

/-- The executable projector establishes the asynchronous runtime relation
for both the acyclic and recursive cases. -/
theorem project_async {n : Nat} {role : Fin n} {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoint : Scoped.Local (Fin n) Label SortName 0} (success : project role global = some endpoint) :
    Async.Projects role (Async.initial global) endpoint := by
  apply projectRecursive_async
  by_cases finite : global.recursionFree = true
  · apply projectRecursive_of_erased finite
    have erased := project_erase role global finite
    rw [success] at erased
    exact erased.symm
  · simpa only [project, ite_eq_right finite] using success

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
