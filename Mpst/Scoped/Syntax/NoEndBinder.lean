import Mpst.Scoped.Async.Local
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Scoped

variable {G Role Label SortName : Type} {d t : Nat}

mutual
  /-- No binder immediately encloses termination, including in continuations. -/
  def Term.NoEndBinder : {d : Nat} → Term G Label SortName d → Prop
    | _, .end | _, .var _ => True
    | _, .mu b => b ≠ .end ∧ b.NoEndBinder
    | _, .branch _ _ _ a as => a.NoEndBinder ∧ as.NoEndBinder
  def Branches.NoEndBinder : {d : Nat} → Branches G Label SortName d → Prop
    | _, .nil => True
    | _, .cons _ _ a as => a.NoEndBinder ∧ as.NoEndBinder
end

namespace Term
variable {a : Term G Label SortName d}

private theorem rename_ne (ne : a ≠ .end) (σ : Fin d → Fin t) : a.rename σ ≠ .end := by
  cases a <;> simp_all [rename]

theorem NoEndBinder.rename (ok : a.NoEndBinder) (σ : Fin d → Fin t) :
    (a.rename σ).NoEndBinder := by
  induction a using Term.rec
    (motive_2 := fun d as => as.NoEndBinder → ∀ {t} (σ : Fin d → Fin t),
      (as.rename σ).NoEndBinder) generalizing t with
  | «end» | var | nil => trivial
  | mu _ ih => exact ⟨rename_ne ok.1 _, ih ok.2 _⟩
  | branch _ _ _ _ _ ih rest => exact ⟨ih ok.1 _, rest ok.2 _⟩
  | cons _ _ _ _ ih rest => rename_i ok t σ; exact ⟨ih ok.1 _, rest ok.2 _⟩

private theorem subst_ne (ne : a ≠ .end) {σ : Fin d → Term G Label SortName t}
    (good : ∀ i, σ i ≠ .end) : a.substitute σ ≠ .end := by
  cases a <;> simp_all [substitute]

theorem NoEndBinder.subst (ok : a.NoEndBinder) (σ : Fin d → Term G Label SortName t)
    (good : ∀ i, σ i ≠ .end ∧ (σ i).NoEndBinder) : (a.substitute σ).NoEndBinder := by
  induction a using Term.rec
    (motive_2 := fun d as => as.NoEndBinder → ∀ {t} (σ : Fin d → Term G Label SortName t),
      (∀ i, σ i ≠ .end ∧ (σ i).NoEndBinder) → (as.substitute σ).NoEndBinder) generalizing t with
  | «end» | nil => trivial
  | var i => exact (good i).2
  | mu _ ih =>
    have lift : ∀ i, liftSubstitution σ i ≠ .end ∧ (liftSubstitution σ i).NoEndBinder := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨by simp [liftSubstitution], trivial⟩
      | succ j => exact ⟨rename_ne (good j).1 _, (good j).2.rename _⟩
    exact ⟨subst_ne ok.1 (fun i => (lift i).1), ih ok.2 _ lift⟩
  | branch _ _ _ _ _ ih rest => exact ⟨ih ok.1 _ good, rest ok.2 _ good⟩
  | cons _ _ _ _ ih rest =>
    rename_i ok t σ good
    exact ⟨ih ok.1 _ good, rest ok.2 _ good⟩

theorem NoEndBinder.opened {b : Term G Label SortName (d+1)} (ok : b.mu.NoEndBinder) :
    b.unfold ≠ .end ∧ b.unfold.NoEndBinder := by
  let σ : Fin (d+1) → Term G Label SortName d := fun i => Fin.cases b.mu Term.var i
  have good : ∀ i, σ i ≠ .end ∧ (σ i).NoEndBinder := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨by simp [σ], ok⟩
    | succ => exact ⟨by simp [σ], trivial⟩
  exact ⟨subst_ne ok.1 (fun i => (good i).1), ok.2.subst _ good⟩

theorem NoEndBinder.ended (ok : a.NoEndBinder) (exp : a.Exposes .end) : a = .end := by
  generalize eq : Term.end = z at exp
  induction exp with
  | «end» => rfl
  | branch => cases eq
  | unfold _ ih => exact (ok.opened.1 ((ih ok.opened.2 eq).trans eq.symm)).elim

theorem NoEndBinder.step {a b : Local Role Label SortName d} {dir peer l args}
    (ok : a.NoEndBinder) (act : Local.Step dir peer l args a b) : b.NoEndBinder := by
  induction act with
  | selectHead => exact ok.1
  | selectTail pos =>
    have rest := ok.2
    clear ok
    induction pos with
    | here => exact rest.1
    | there _ ih => exact ih rest.2
  | unfold _ ih => exact ih ok.opened.2

end Term
end Mpst.Scoped
