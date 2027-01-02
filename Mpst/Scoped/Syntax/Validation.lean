import Mpst.Scoped.Syntax.Expose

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

omit [DecidableEq Label] in
private theorem Branches.labels_rename {source target : Nat} (rho : Fin source → Fin target) :
    ∀ (rest : Branches Guard Label SortName source), (rest.rename rho).labels = rest.labels
  | .nil => rfl
  | .cons _ _ _ rest => by simp only [Branches.rename, Branches.labels, rest.labels_rename rho]

omit [DecidableEq Label] in
private theorem Branches.labels_substitute {source target : Nat} (sigma : Fin source → Term Guard Label SortName target) :
    ∀ (rest : Branches Guard Label SortName source), (rest.substitute sigma).labels = rest.labels
  | .nil => rfl
  | .cons _ _ _ rest => by simp only [Branches.substitute, Branches.labels, rest.labels_substitute sigma]

mutual
  theorem Term.distinctLabels_rename :
      ∀ {source target : Nat} (term : Term Guard Label SortName source) (rho : Fin source → Fin target),
        (term.rename rho).distinctLabels = term.distinctLabels
    | _, _, .end, _ | _, _, .var _, _ => rfl
    | _, _, .mu body, rho => body.distinctLabels_rename (liftRenaming rho)
    | _, _, .branch _ _ _ first rest, rho => by
      simp only [Term.rename, Term.distinctLabels, rest.labels_rename rho,
        first.distinctLabels_rename rho, rest.distinctAlternatives_rename rho]

  theorem Branches.distinctAlternatives_rename :
      ∀ {source target : Nat} (rest : Branches Guard Label SortName source) (rho : Fin source → Fin target),
        (rest.rename rho).distinctAlternatives = rest.distinctAlternatives
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ first rest, rho => by
      simp only [Branches.rename, Branches.distinctAlternatives,
        first.distinctLabels_rename rho, rest.distinctAlternatives_rename rho]
end

mutual
  theorem Term.distinctLabels_substitute :
      ∀ {source target : Nat} (term : Term Guard Label SortName source)
        (sigma : Fin source → Term Guard Label SortName target),
        term.distinctLabels → (∀ index, (sigma index).distinctLabels) → (term.substitute sigma).distinctLabels
    | _, _, .end, _, _, _ => rfl
    | _, _, .var index, _, _, valid => valid index
    | _, _, .mu body, sigma, distinct, valid => by
      apply body.distinctLabels_substitute (liftSubstitution sigma) distinct
      intro index
      cases index using Fin.cases with
      | zero => rfl
      | succ earlier =>
        simpa only [liftSubstitution, Fin.cases_succ, Term.distinctLabels_rename] using valid earlier
    | _, _, .branch _ _ _ first rest, sigma, distinct, valid => by
      simp only [Term.distinctLabels, Bool.and_eq_true] at distinct
      simp only [Term.substitute, Term.distinctLabels, rest.labels_substitute sigma, Bool.and_eq_true]
      exact ⟨⟨distinct.1.1, first.distinctLabels_substitute sigma distinct.1.2 valid⟩,
        rest.distinctAlternatives_substitute sigma distinct.2 valid⟩

  theorem Branches.distinctAlternatives_substitute :
      ∀ {source target : Nat} (rest : Branches Guard Label SortName source)
        (sigma : Fin source → Term Guard Label SortName target),
        rest.distinctAlternatives → (∀ index, (sigma index).distinctLabels) →
        (rest.substitute sigma).distinctAlternatives
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons _ _ first rest, sigma, distinct, valid => by
      simp only [Branches.distinctAlternatives, Bool.and_eq_true] at distinct
      simp only [Branches.substitute, Branches.distinctAlternatives, Bool.and_eq_true]
      exact ⟨first.distinctLabels_substitute sigma distinct.1 valid,
        rest.distinctAlternatives_substitute sigma distinct.2 valid⟩
end

theorem Term.distinctLabels_unfold {depth : Nat} {body : Term Guard Label SortName (depth + 1)}
    (distinct : body.distinctLabels) : body.unfold.distinctLabels := by
  apply body.distinctLabels_substitute _ distinct
  intro index
  cases index using Fin.cases
  · exact distinct
  · rfl

theorem Term.Exposes.distinctLabels {depth : Nat} {before head : Term Guard Label SortName depth}
    (exposed : Term.Exposes before head) (distinct : before.distinctLabels) : head.distinctLabels := by
  induction exposed with
  | «end» | branch => exact distinct
  | unfold _ ih => exact ih (Term.distinctLabels_unfold distinct)

end Labels

end Mpst.Scoped
