import Mpst.Theory.Synchronous

namespace Mpst

inductive Direction where
  | send
  | receive
  deriving DecidableEq, Repr

/-- Local syntax of the erased projection model. The scoped interface returns
`Mpst.Scoped.Local` after reifying the projection. -/
inductive Local (Role Label SortName : Type) where
  | end
  | branch (dir : Direction) (peer : Role)
      (first : Label × List SortName × Local Role Label SortName)
      (rest : List (Label × List SortName × Local Role Label SortName))
  | mu (body : Local Role Label SortName)
  | var (index : Nat)
  deriving Repr

namespace Local

variable {Role Label SortName : Type}

abbrev Alternative (Role Label SortName : Type) :=
  Label × List SortName × Local Role Label SortName

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

mutual
  private def decideLocal : (left right : Local Role Label SortName) → Decidable (left = right)
    | .end, .end => isTrue rfl
    | .branch dir peer first rest, .branch dir' peer' first' rest' =>
      letI := decideAlternative first first'
      letI := decideAlternatives rest rest'
      decidable_of_iff (dir = dir' ∧ peer = peer' ∧ first = first' ∧ rest = rest')
        (by rw [Local.branch.injEq])
    | .mu body, .mu body' =>
      letI := decideLocal body body'
      decidable_of_iff (body = body') (by rw [Local.mu.injEq])
    | .var index, .var index' =>
      decidable_of_iff (index = index') (by rw [Local.var.injEq])
    | .end, .branch ..
    | .end, .mu _
    | .end, .var _
    | .branch .., .end
    | .branch .., .mu _
    | .branch .., .var _
    | .mu _, .end
    | .mu _, .branch ..
    | .mu _, .var _
    | .var _, .end
    | .var _, .branch ..
    | .var _, .mu _ => isFalse (by intro h; cases h)

  private def decideAlternative :
      (left right : Alternative Role Label SortName) → Decidable (left = right)
    | (label, sorts, next), (label', sorts', next') =>
      letI := decideLocal next next'
      decidable_of_iff (label = label' ∧ sorts = sorts' ∧ next = next')
        (by rw [Prod.mk.injEq, Prod.mk.injEq])

  private def decideAlternatives :
      (left right : List (Alternative Role Label SortName)) → Decidable (left = right)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | first :: rest, first' :: rest' =>
      letI := decideAlternative first first'
      letI := decideAlternatives rest rest'
      decidable_of_iff (first = first' ∧ rest = rest') (by rw [List.cons.injEq])
end

instance : DecidableEq (Local Role Label SortName) := decideLocal

/-- Plain merge accepts a choice invisible to an observer when their
continuation is the same in every alternative. -/
def merge (first : Local Role Label SortName) (rest : List (Local Role Label SortName)) :
    Option (Local Role Label SortName) :=
  if rest.all (fun next => decide (next = first)) then some first else none

theorem merge_eq_some {first result : Local Role Label SortName}
    {rest : List (Local Role Label SortName)} :
    merge first rest = some result ↔ result = first ∧ ∀ next ∈ rest, next = first := by
  unfold merge
  by_cases agree : rest.all (fun next => decide (next = first)) = true
  · have same : ∀ next ∈ rest, next = first := by simpa using agree
    simp only [ite_eq_left agree, Option.some.injEq]
    exact ⟨fun eq => ⟨eq.symm, same⟩, fun ⟨eq, _⟩ => eq.symm⟩
  · have different : ¬ (∀ next ∈ rest, next = first) := by simpa using agree
    simp [agree, different]

end Local

namespace Global

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

mutual
  /-- Project an acyclic global type onto an observer. A hidden choice is
  accepted by plain merge, and choices must have distinct labels. -/
  def project (observer : Role) : Global Role Label SortName → Option (Local Role Label SortName)
    | .end => some .end
    | .comm sender receiver _ first rest => do
      if ¬ ((first :: rest).map Prod.fst).Nodup then none
      else
        let first ← projectAlternative observer first
        let rest ← projectAlternatives observer rest
        if observer = sender then
          some (.branch .send receiver first rest)
        else if observer = receiver then
          some (.branch .receive sender first rest)
        else
          Local.merge first.2.2 (rest.map (fun alt => alt.2.2))
    | .mu _ | .var _ => none

  def projectAlternative (observer : Role) :
      Alternative Role Label SortName → Option (Local.Alternative Role Label SortName)
    | (label, payloads, next) => do
      let localNext ← project observer next
      some (label, payloads, localNext)

  def projectAlternatives (observer : Role) :
      List (Alternative Role Label SortName) → Option (List (Local.Alternative Role Label SortName))
    | [] => some []
    | first :: rest => do
      let localFirst ← projectAlternative observer first
      let localRest ← projectAlternatives observer rest
      some (localFirst :: localRest)
end

end Global

end Mpst
