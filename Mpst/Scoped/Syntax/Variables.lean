import Mpst.Scoped.Syntax.Term

namespace Mpst.Scoped

variable {Guard Label SortName : Type}

mutual
  /-- Whether the given free index occurs in the scoped term. -/
  def Term.usesVar : {depth : Nat} → Term Guard Label SortName depth → Fin depth → Bool
    | _, .end, _ => false
    | _, .var used, index => decide (used = index)
    | _, .mu body, index => body.usesVar index.succ
    | _, .branch _ _ _ first rest, index => first.usesVar index || rest.usesVar index

  def Branches.usesVar : {depth : Nat} → Branches Guard Label SortName depth → Fin depth → Bool
    | _, .nil, _ => false
    | _, .cons _ _ first rest, index => first.usesVar index || rest.usesVar index
end

mutual
  theorem Term.usesVar_rename_iff : ∀ {source target : Nat} (term : Term Guard Label SortName source)
      (rho : Fin source → Fin target) (wanted : Fin target),
      (term.rename rho).usesVar wanted = true ↔ ∃ i, term.usesVar i = true ∧ rho i = wanted
    | _, _, .end, _, _ => by simp [Term.rename, Term.usesVar]
    | _, _, .var index, _, _ => by simp [Term.rename, Term.usesVar]
    | _, _, .mu body, rho, wanted => by
      simp only [Term.rename, Term.usesVar, body.usesVar_rename_iff]
      constructor
      · rintro ⟨index, used, renamed⟩
        cases index using Fin.cases with
        | zero => exact (Fin.succ_ne_zero wanted renamed.symm).elim
        | succ index => exact ⟨index, used, by simpa [liftRenaming] using renamed⟩
      · rintro ⟨index, used, renamed⟩
        exact ⟨index.succ, used, by simp [liftRenaming, renamed]⟩
    | _, _, .branch _ _ _ first rest, rho, wanted => by
      simp only [Term.rename, Term.usesVar, Bool.or_eq_true, first.usesVar_rename_iff,
        rest.usesVar_rename_iff, or_and_right, exists_or]

  theorem Branches.usesVar_rename_iff : ∀ {source target : Nat} (rest : Branches Guard Label SortName source)
      (rho : Fin source → Fin target) (wanted : Fin target),
      (rest.rename rho).usesVar wanted = true ↔ ∃ i, rest.usesVar i = true ∧ rho i = wanted
    | _, _, .nil, _, _ => by simp [Branches.rename, Branches.usesVar]
    | _, _, .cons _ _ first rest, rho, wanted => by
      simp only [Branches.rename, Branches.usesVar, Bool.or_eq_true, first.usesVar_rename_iff,
        rest.usesVar_rename_iff, or_and_right, exists_or]
end

private theorem usesVar_rename_succ_zero {source : Nat}
    (term : Term Guard Label SortName source) : (term.rename Fin.succ).usesVar 0 = false := by
  apply Bool.eq_false_iff.mpr
  simp [term.usesVar_rename_iff, Fin.succ_ne_zero]

private theorem usesVar_rename_succ {source : Nat}
    (term : Term Guard Label SortName source) (wanted : Fin source) :
    (term.rename Fin.succ).usesVar wanted.succ = term.usesVar wanted := by
  apply Bool.eq_iff_iff.mpr
  rw [term.usesVar_rename_iff]
  simp

private theorem usesVar_liftSubstitution {source target : Nat}
    (sigma : Fin source → Term Guard Label SortName target) (index : Fin (source + 1)) :
    (liftSubstitution sigma index).usesVar 0 = decide (index = 0) := by
  cases index using Fin.cases with
  | zero => rfl
  | succ index => simp [liftSubstitution, usesVar_rename_succ_zero, Fin.succ_ne_zero]

mutual
  theorem Term.usesVar_substitute_iff :
      ∀ {source target : Nat} (term : Term Guard Label SortName source)
      (sigma : Fin source → Term Guard Label SortName target) (wanted : Fin target),
      (term.substitute sigma).usesVar wanted = true ↔
        ∃ i, term.usesVar i = true ∧ (sigma i).usesVar wanted = true
    | _, _, .end, _, _ => by simp [Term.substitute, Term.usesVar]
    | _, _, .var index, sigma, _ => by simp [Term.substitute, Term.usesVar]
    | _, _, .mu body, sigma, wanted => by
      simp only [Term.substitute, Term.usesVar, body.usesVar_substitute_iff]
      constructor
      · rintro ⟨index, used, replaced⟩
        cases index using Fin.cases with
        | zero =>
          have same : (0 : Fin (_ + 1)) = wanted.succ := of_decide_eq_true replaced
          exact (Fin.succ_ne_zero wanted same.symm).elim
        | succ index => exact ⟨index, used, by simpa [liftSubstitution, usesVar_rename_succ] using replaced⟩
      · rintro ⟨index, used, replaced⟩
        exact ⟨index.succ, used, by simpa [liftSubstitution, usesVar_rename_succ] using replaced⟩
    | _, _, .branch _ _ _ first rest, sigma, wanted => by
      simp only [Term.substitute, Term.usesVar, first.usesVar_substitute_iff, rest.usesVar_substitute_iff,
        Bool.or_eq_true, or_and_right, exists_or]

  private theorem Branches.usesVar_substitute_iff :
      ∀ {source target : Nat} (rest : Branches Guard Label SortName source)
      (sigma : Fin source → Term Guard Label SortName target) (wanted : Fin target),
      (rest.substitute sigma).usesVar wanted = true ↔
        ∃ i, rest.usesVar i = true ∧ (sigma i).usesVar wanted = true
    | _, _, .nil, _, _ => by simp [Branches.substitute, Branches.usesVar]
    | _, _, .cons _ _ first rest, sigma, wanted => by
      simp only [Branches.substitute, Branches.usesVar, first.usesVar_substitute_iff, rest.usesVar_substitute_iff,
        Bool.or_eq_true, or_and_right, exists_or]
end

theorem Term.usesVar_under_rename {source target : Nat}
    (body : Term Guard Label SortName (source + 1)) (rho : Fin source → Fin target) :
    (body.rename (liftRenaming rho)).usesVar 0 = body.usesVar 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [body.usesVar_rename_iff]
  constructor
  · rintro ⟨index, used, renamed⟩
    cases index using Fin.cases with
    | zero => exact used
    | succ index => exact (Fin.succ_ne_zero (rho index) renamed).elim
  · exact fun used => ⟨0, used, rfl⟩

theorem Term.usesVar_under_substitute {source target : Nat}
    (body : Term Guard Label SortName (source + 1)) (sigma : Fin source → Term Guard Label SortName target) :
    (body.substitute (liftSubstitution sigma)).usesVar 0 = body.usesVar 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [body.usesVar_substitute_iff]
  simp [usesVar_liftSubstitution]

end Mpst.Scoped
