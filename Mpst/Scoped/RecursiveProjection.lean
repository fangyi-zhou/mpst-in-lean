import Mpst.Scoped.Global
import Mpst.Scoped.Local

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type}

mutual
  /-- Every branch continuation is free of recursion binders and variables. -/
  def Term.recursionFree : {depth : Nat} → Term Guard Label SortName depth → Bool
    | _, .end => true
    | _, .mu _ | _, .var _ => false
    | _, .branch _ _ _ next rest => next.recursionFree && rest.recursionFree

  def Branches.recursionFree : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.recursionFree && rest.recursionFree
end

private abbrev BinderFlags (depth : Nat) := Fin depth → Bool

mutual
  private def Term.guardedFrom : {depth : Nat} → BinderFlags depth → Term Guard Label SortName depth → Bool
    | _, _, .end => true
    | _, flags, .var index => flags index
    | _, flags, .mu body => body.guardedFrom (Fin.cases false flags)
    | _, _, .branch _ _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations

  private def Branches.guardedContinuations : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations
end

/-- Every jump to a binder introduced by this term crosses at least one action.
The free variables of an open term are assumed to have been guarded already. -/
def Term.guarded {depth : Nat} (term : Term Guard Label SortName depth) : Bool :=
  term.guardedFrom (fun _ => true)

namespace Global

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

local notation "G" => Scoped.Global Role Label SortName
local notation "L" => Scoped.Local Role Label SortName
local notation "GBranches" => Branches (Channel Role) Label SortName
local notation "LBranches" => Branches (Direction × Role) Label SortName

private def labels : {depth : Nat} → GBranches depth → List Label
  | _, .nil => []
  | _, .cons label _ _ rest => label :: labels rest

mutual
  private def distinctLabels : {depth : Nat} → G depth → Bool
    | _, .end | _, .var _ => true
    | _, .mu body => distinctLabels body
    | _, .branch _ label _ next rest =>
      decide (label :: labels rest).Nodup && distinctLabels next && distinctAlternatives rest

  private def distinctAlternatives : {depth : Nat} → GBranches depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => distinctLabels next && distinctAlternatives rest
end

mutual
  -- Bound flags record whether a jump can lead to an action of the observer.
  -- At a binder, the least solution starts with its own flag set to false.
  private def observes (role : Role) : {depth : Nat} → BinderFlags depth → G depth → Bool
    | _, _, .end => false
    | _, flags, .var index => flags index
    | _, flags, .mu body => observes role (Fin.cases false flags) body
    | _, flags, .branch channel _ _ next rest =>
      decide (role = channel.sender ∨ role = channel.receiver) ||
        observes role flags next || observesAlternatives role flags rest

  private def observesAlternatives (role : Role) : {depth : Nat} →
      BinderFlags depth → GBranches depth → Bool
    | _, _, .nil => false
    | _, flags, .cons _ _ next rest => observes role flags next || observesAlternatives role flags rest
end

private def allSame {depth : Nat} (first : L depth) : LBranches depth → Bool
  | .nil => true
  | .cons _ _ next rest => decide (Local.erase first = Local.erase next) && allSame first rest

private def bindLocal {depth : Nat} (body : L (depth + 1)) : L depth :=
  match body with
  | .end => .end
  | .var index => Fin.cases (.mu body) .var index
  | _ => .mu body

mutual
  private def projectBody (role : Role) : {depth : Nat} → G depth → Option (L depth)
    | _, .end => some .end
    | _, .var index => some (.var index)
    | _, .mu body =>
      if observes role (Fin.cases false (fun _ => true)) body then
        bindLocal <$> projectBody role body
      else some .end
    | _, .branch channel label sorts next rest => do
      let head ← projectBody role next
      let tail ← projectAlternatives role rest
      if role = channel.sender then
        some (.branch (.send, channel.receiver) label sorts head tail)
      else if role = channel.receiver then
        some (.branch (.receive, channel.sender) label sorts head tail)
      else if allSame head tail then some head else none

  private def projectAlternatives (role : Role) : {depth : Nat} → GBranches depth → Option (LBranches depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      return .cons label sorts (← projectBody role next) (← projectAlternatives role rest)
end

/-- Project guarded recursion with plain merge. An entirely unobservable loop
projects to termination. Every retained local back edge must be guarded by a
visible action. Free indices in an open input are treated as already guarded. -/
def projectRecursive {depth : Nat} (role : Role) (global : G depth) : Option (L depth) := do
  if !(global.guarded && distinctLabels global) then none
  else
    let localType ← projectBody role global
    if localType.guarded then some localType else none

theorem projectRecursive_guarded {depth : Nat} {role : Role} {global : G depth} {localType : L depth}
    (success : projectRecursive role global = some localType) : localType.guarded := by
  by_cases valid : (global.guarded && distinctLabels global) = true
  · cases result : projectBody role global with
    | none => simp [projectRecursive, valid, result] at success
    | some candidate =>
      by_cases guarded : candidate.guarded = true
      · have same : candidate = localType := by simpa [projectRecursive, valid, result, guarded] using success
        exact same ▸ guarded
      · simp [projectRecursive, valid, result, guarded] at success
  · simp [projectRecursive, valid] at success

end Global

end Mpst.Scoped
