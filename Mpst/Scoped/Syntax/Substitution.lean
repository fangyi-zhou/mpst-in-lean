import Mpst.Scoped.Syntax.Term

namespace Mpst.Scoped

variable {Guard Label SortName : Type}
variable {a b c : Nat}

@[simp] theorem liftRenaming_zero (rename : Fin a → Fin b) :
    liftRenaming rename 0 = 0 := by simp [liftRenaming]

@[simp] theorem liftRenaming_succ (rename : Fin a → Fin b) (index : Fin a) :
    liftRenaming rename index.succ = (rename index).succ := by simp [liftRenaming]

@[simp] theorem liftSubstitution_zero (subst : Fin a → Term Guard Label SortName b) :
    liftSubstitution subst 0 = .var 0 := by simp [liftSubstitution]

@[simp] theorem liftSubstitution_succ (subst : Fin a → Term Guard Label SortName b) (index : Fin a) :
    liftSubstitution subst index.succ = (subst index).rename Fin.succ := by simp [liftSubstitution]

private theorem liftRenaming_id : liftRenaming (id : Fin a → Fin a) = id := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp

private theorem liftRenaming_comp (rho : Fin a → Fin b) (sigma : Fin b → Fin c) :
    liftRenaming sigma ∘ liftRenaming rho = liftRenaming (sigma ∘ rho) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Function.comp_def]

mutual
  @[simp] theorem Term.rename_id : ∀ {depth : Nat} (term : Term Guard Label SortName depth),
      term.rename id = term
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => by
      rw [Term.rename, liftRenaming_id, Term.rename_id body]
    | _, .branch _ _ _ next rest => by
      rw [Term.rename, Term.rename_id next, Branches.rename_id rest]

  @[simp] theorem Branches.rename_id : ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
      rest.rename id = rest
    | _, .nil => rfl
    | _, .cons _ _ next rest => by
      rw [Branches.rename, Term.rename_id next, Branches.rename_id rest]
end

mutual
  theorem Term.rename_rename : ∀ {a b c : Nat} (term : Term Guard Label SortName a)
      (rho : Fin a → Fin b) (sigma : Fin b → Fin c),
      (term.rename rho).rename sigma = term.rename (sigma ∘ rho)
    | _, _, _, .end, _, _ => rfl
    | _, _, _, .var _, _, _ => rfl
    | _, _, _, .mu body, rho, sigma => by
      simp only [Term.rename, Term.rename_rename body, liftRenaming_comp]
    | _, _, _, .branch _ _ _ next rest, _, _ => by
      simp only [Term.rename, Term.rename_rename next, Branches.rename_rename rest]

  theorem Branches.rename_rename : ∀ {a b c : Nat} (rest : Branches Guard Label SortName a)
      (rho : Fin a → Fin b) (sigma : Fin b → Fin c),
      (rest.rename rho).rename sigma = rest.rename (sigma ∘ rho)
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.rename, Term.rename_rename next, Branches.rename_rename rest]
end

private theorem liftSubstitution_var :
    liftSubstitution (Term.var : Fin a → Term Guard Label SortName a) = Term.var := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Term.rename]

mutual
  @[simp] theorem Term.substitute_var : ∀ {depth : Nat} (term : Term Guard Label SortName depth),
      term.substitute .var = term
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => by
      rw [Term.substitute, liftSubstitution_var, Term.substitute_var body]
    | _, .branch _ _ _ next rest => by
      rw [Term.substitute, Term.substitute_var next, Branches.substitute_var rest]

  @[simp] theorem Branches.substitute_var :
      ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
      rest.substitute .var = rest
    | _, .nil => rfl
    | _, .cons _ _ next rest => by
      rw [Branches.substitute, Term.substitute_var next, Branches.substitute_var rest]
end

@[simp] theorem Term.substitute_closed (term : Term Guard Label SortName 0) :
    term.substitute Fin.elim0 = term := by
  have same : (Fin.elim0 : Fin 0 → Term Guard Label SortName 0) = Term.var :=
    funext fun index => index.elim0
  rw [same, Term.substitute_var]

private theorem liftRenaming_as_substitution (rho : Fin a → Fin b) :
    liftSubstitution (fun index => (Term.var (rho index) : Term Guard Label SortName b)) =
      fun index => Term.var (liftRenaming rho index) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Term.rename]

mutual
  theorem Term.rename_eq_substitute : ∀ {a b : Nat} (term : Term Guard Label SortName a)
      (rho : Fin a → Fin b), term.rename rho = term.substitute (fun index => .var (rho index))
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, _ => by
      simp only [Term.rename, Term.substitute, Term.rename_eq_substitute body, liftRenaming_as_substitution]
    | _, _, .branch _ _ _ next rest, _ => by
      simp only [Term.rename, Term.substitute, Term.rename_eq_substitute next, Branches.rename_eq_substitute rest]

  theorem Branches.rename_eq_substitute : ∀ {a b : Nat} (rest : Branches Guard Label SortName a)
      (rho : Fin a → Fin b), rest.rename rho = rest.substitute (fun index => .var (rho index))
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [Branches.rename, Branches.substitute, Term.rename_eq_substitute next,
        Branches.rename_eq_substitute rest]
end

private theorem liftSubstitution_comp_rename (rho : Fin a → Fin b)
    (sigma : Fin b → Term Guard Label SortName c) :
    liftSubstitution sigma ∘ liftRenaming rho = liftSubstitution (sigma ∘ rho) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Function.comp_def]

mutual
  theorem Term.substitute_rename : ∀ {a b c : Nat} (term : Term Guard Label SortName a)
      (rho : Fin a → Fin b) (sigma : Fin b → Term Guard Label SortName c),
      (term.rename rho).substitute sigma = term.substitute (sigma ∘ rho)
    | _, _, _, .end, _, _ => rfl
    | _, _, _, .var _, _, _ => rfl
    | _, _, _, .mu body, _, _ => by
      simp only [Term.rename, Term.substitute, Term.substitute_rename body, liftSubstitution_comp_rename]
    | _, _, _, .branch _ _ _ next rest, _, _ => by
      simp only [Term.rename, Term.substitute, Term.substitute_rename next, Branches.substitute_rename rest]

  theorem Branches.substitute_rename : ∀ {a b c : Nat} (rest : Branches Guard Label SortName a)
      (rho : Fin a → Fin b) (sigma : Fin b → Term Guard Label SortName c),
      (rest.rename rho).substitute sigma = rest.substitute (sigma ∘ rho)
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.rename, Branches.substitute, Term.substitute_rename next, Branches.substitute_rename rest]
end

private theorem rename_liftSubstitution (sigma : Fin a → Term Guard Label SortName b)
    (rho : Fin b → Fin c) :
    (fun index => (liftSubstitution sigma index).rename (liftRenaming rho)) =
      liftSubstitution (fun index => (sigma index).rename rho) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · simp [Term.rename]
  · simp [Term.rename_rename, Function.comp_def]

mutual
  theorem Term.rename_substitute : ∀ {a b c : Nat} (term : Term Guard Label SortName a)
      (sigma : Fin a → Term Guard Label SortName b) (rho : Fin b → Fin c),
      (term.substitute sigma).rename rho = term.substitute (fun index => (sigma index).rename rho)
    | _, _, _, .end, _, _ => rfl
    | _, _, _, .var _, _, _ => rfl
    | _, _, _, .mu body, _, _ => by
      simp only [Term.rename, Term.substitute, Term.rename_substitute body, rename_liftSubstitution]
    | _, _, _, .branch _ _ _ next rest, _, _ => by
      simp only [Term.rename, Term.substitute, Term.rename_substitute next, Branches.rename_substitute rest]

  theorem Branches.rename_substitute : ∀ {a b c : Nat} (rest : Branches Guard Label SortName a)
      (sigma : Fin a → Term Guard Label SortName b) (rho : Fin b → Fin c),
      (rest.substitute sigma).rename rho = rest.substitute (fun index => (sigma index).rename rho)
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.rename, Branches.substitute, Term.rename_substitute next, Branches.rename_substitute rest]
end

private theorem substitute_liftSubstitution (sigma : Fin a → Term Guard Label SortName b)
    (tau : Fin b → Term Guard Label SortName c) :
    (fun index => (liftSubstitution sigma index).substitute (liftSubstitution tau)) =
      liftSubstitution (fun index => (sigma index).substitute tau) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · simp [Term.substitute]
  · simp [Term.substitute_rename, Term.rename_substitute, Function.comp_def]

mutual
  /-- Parallel substitutions compose pointwise in the target context. -/
  theorem Term.substitute_substitute : ∀ {a b c : Nat} (term : Term Guard Label SortName a)
      (sigma : Fin a → Term Guard Label SortName b) (tau : Fin b → Term Guard Label SortName c),
      (term.substitute sigma).substitute tau = term.substitute (fun index => (sigma index).substitute tau)
    | _, _, _, .end, _, _ => rfl
    | _, _, _, .var _, _, _ => rfl
    | _, _, _, .mu body, _, _ => by
      simp only [Term.substitute, Term.substitute_substitute body, substitute_liftSubstitution]
    | _, _, _, .branch _ _ _ next rest, _, _ => by
      simp only [Term.substitute, Term.substitute_substitute next, Branches.substitute_substitute rest]

  theorem Branches.substitute_substitute : ∀ {a b c : Nat} (rest : Branches Guard Label SortName a)
      (sigma : Fin a → Term Guard Label SortName b) (tau : Fin b → Term Guard Label SortName c),
      (rest.substitute sigma).substitute tau = rest.substitute (fun index => (sigma index).substitute tau)
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.substitute, Term.substitute_substitute next, Branches.substitute_substitute rest]
end

theorem Term.rename_unfold (rho : Fin a → Fin b) (body : Term Guard Label SortName (a + 1)) :
    body.unfold.rename rho = (body.rename (liftRenaming rho)).unfold := by
  unfold Term.unfold
  rw [Term.rename_substitute, Term.substitute_rename]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Term.rename]

theorem Term.substitute_unfold (sigma : Fin a → Term Guard Label SortName b)
    (body : Term Guard Label SortName (a + 1)) :
    body.unfold.substitute sigma = (body.substitute (liftSubstitution sigma)).unfold := by
  unfold Term.unfold
  rw [Term.substitute_substitute, Term.substitute_substitute]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · simp [Term.substitute]
  · simp [Term.substitute, Term.substitute_rename, Function.comp_def]

/-- Closing a recursive body and unfolding it extends the closing environment
with the closed recursive type at the newly introduced index. -/
theorem Term.unfold_liftSubstitution (body : Term Guard Label SortName (a + 1))
    (sigma : Fin a → Term Guard Label SortName b) :
    (body.substitute (liftSubstitution sigma)).unfold =
      body.substitute (Fin.cases (.mu (body.substitute (liftSubstitution sigma))) sigma) := by
  unfold Term.unfold
  rw [Term.substitute_substitute]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · rfl
  · simp [Term.substitute_rename, Function.comp_def]

end Mpst.Scoped
