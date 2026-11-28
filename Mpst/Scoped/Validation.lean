import Mpst.Scoped

namespace Mpst.Scoped

variable {Guard Label SortName : Type}

mutual
  def Term.guardedFrom : {depth : Nat} → (Fin depth → Bool) → Term Guard Label SortName depth → Bool
    | _, _, .end => true
    | _, flags, .var index => flags index
    | _, flags, .mu body => body.guardedFrom (Fin.cases false flags)
    | _, _, .branch _ _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations

  def Branches.guardedContinuations : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations
end

/-- Every jump to a binder introduced by this term crosses at least one action.
The free variables of an open term are assumed to have been guarded already. -/
def Term.guarded {depth : Nat} (term : Term Guard Label SortName depth) : Bool :=
  term.guardedFrom (fun _ => true)

/-- Each alternative is guarded, with the surrounding action guarding the
binders already in scope. -/
def Branches.guarded {depth : Nat} (branches : Branches Guard Label SortName depth) : Bool :=
  branches.guardedContinuations

@[simp] theorem Branches.guarded_nil {depth : Nat} :
    (Branches.nil : Branches Guard Label SortName depth).guarded = true := rfl

@[simp] theorem Branches.guarded_cons {depth : Nat} (label : Label) (sorts : List SortName)
    (next : Term Guard Label SortName depth) (rest : Branches Guard Label SortName depth) :
    (Branches.cons label sorts next rest).guarded = (next.guarded && rest.guarded) := rfl

/-- A branch directly below a binder guards occurrences of that binder. -/
theorem Term.guarded_mu_branch {depth : Nat} (guard : Guard) (label : Label) (sorts : List SortName)
    {next : Term Guard Label SortName (depth + 1)} {rest : Branches Guard Label SortName (depth + 1)}
    (headGuarded : next.guarded) (tailGuarded : rest.guarded) :
    (Term.mu (.branch guard label sorts next rest)).guarded :=
  Bool.and_eq_true_iff.mpr ⟨headGuarded, tailGuarded⟩

section Labels

variable [DecidableEq Label]

mutual
  def Term.distinctLabels : {depth : Nat} → Term Guard Label SortName depth → Bool
    | _, .end | _, .var _ => true
    | _, .mu body => body.distinctLabels
    | _, .branch _ label _ next rest =>
      decide (label :: rest.labels).Nodup && next.distinctLabels && rest.distinctAlternatives

  def Branches.distinctAlternatives : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.distinctLabels && rest.distinctAlternatives
end

end Labels

end Mpst.Scoped
