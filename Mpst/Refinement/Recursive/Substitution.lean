import Mpst.Refinement.Recursive.Weakening

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k d w t j : Nat} {L : Type} {σ : GSub n L j d t}
  {Γ : World n (Fin k)} {Δ : Params n k d} {Φ : Params n k t} {ρ : Fin j → Fin k}

/-- If one variable survives a substitution, every use of it still
    witnesses a use of its target, even under other binders. -/
theorem uses_inst (g : Global n L k d) (ρ : Fin j → Fin k) (i : Fin d) (u : Fin t)
    (keep : ∀ {w} (π : Fin j → Fin w) a, uses (σ π i a) u = true)
    (h : uses g i = true) : uses (inst σ ρ g) u = true := by
  induction g generalizing t with
  | stop => contradiction
  | call => simp [uses] at h; subst i; exact keep _ _
  | loop _ _ _ _ ih =>
    exact ih _ i.succ u.succ (fun π a => uses_rename (σ π i a) id Fin.succ u (keep π a)) h
  | choice _ _ _ _ ih =>
    simp only [inst, uses, decide_eq_true_eq] at h ⊢
    obtain ⟨v, hv⟩ := h
    exact ⟨v, ih v _ i u keep hv⟩

/-- The call site can lie below further data binders. The argument
    already lives there, while the declaration is transported by η. -/
structure Admits (Γ : World n (Fin k)) (Δ : Params n k d) (Φ : Params n k t)
    (σ : GSub n L j d t) (ρ : Fin j → Fin k) : Prop where
  live : ∀ r, Supports r (fun i => (Δ i).live r) (fun i => (Φ i).live r) σ
  call : ∀ {w} (η : Fin k → Fin w) {Ω : World n (Fin w)} {Ψ : Params n w t},
    Transport η Γ Ω → Tracks η id Φ Ψ → ∀ i a,
    ChecksArg Ω (Δ i).knows (reTy η (Δ i).ty) a → Forms Ω Ψ (σ (η ∘ ρ) i a)

theorem Admits.shifted (h : Admits Γ Δ Φ σ ρ) (p ty) :
    Admits (bindData Γ p ty) (shift Δ) (shift Φ) σ (Fin.succ ∘ ρ) := by
  refine ⟨h.live, ?_⟩
  intro w η Ω Ψ tr vars i a arg
  apply h.call (η ∘ Fin.succ) ((Transport.succ _ p ty).trans tr)
  · intro u
    simpa only [shift, Param.reindex, reTy_comp] using vars u
  · simpa only [shift, reTy_comp] using arg

theorem Admits.support_eq (h : Admits Γ Δ Φ σ ρ) (body : Global n L (k+1) (d+1)) :
    support Φ (inst (lift σ) (Fin.succ ∘ ρ) body) = support Δ body := by
  funext r
  exact occurs_inst r body _ _ _ _ (Supports.lifted (h.live r) false)

private theorem live_enter (Δ : Params n k d) (p ty)
    (body : Global n L (k+1) (d+1)) (r : Fin n) :
    (fun i => (enter Δ p ty body i).live r) =
      push (support Δ body r) (fun i => (Δ i).live r) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Admits.entered (h : Admits Γ Δ Φ σ ρ) (p ty) (body : Global n L (k+1) (d+1)) :
    Admits (bindData Γ p ty) (enter Δ p ty body)
      (enter Φ p ty (inst (lift σ) (Fin.succ ∘ ρ) body)) (lift σ) (Fin.succ ∘ ρ) := by
  constructor
  · intro r
    rw [live_enter, live_enter, h.support_eq]
    exact Supports.lifted (h.live r) _
  · intro w η Ω Ψ tr vars i a arg
    cases i using Fin.cases with
    | zero =>
      apply Forms.call
      have e := vars 0
      simp only [id_eq, enter, push_zero, Param.reindex] at e
      rw [e]
      exact arg
    | succ i =>
      let Ψ' : Params n w t := fun u => Ψ u.succ
      have follow : Tracks η id (shift Φ) Ψ' := fun u => vars u.succ
      have ok := (h.shifted p ty).call η tr follow i a arg
      apply ok.renamed (Transport.refl Ω) (θ := Fin.succ)
      intro u
      simp [Ψ', Param.reindex]


theorem Forms.instantiated {g : Global n L k d} (ok : Forms Γ Δ g)
    (h : Admits Γ Δ Φ σ ρ) : Forms Γ Φ (inst σ ρ g) := by
  induction ok generalizing t with
  | stop => exact .stop
  | @call _ _ _ _ i a arg =>
    apply h.call id (Transport.refl _) _ i a
    · simpa using arg
    · intro u; simp [Param.reindex]
  | @loop _ _ _ _ p ty _ body guard used ne active init _ ih =>
    apply Forms.loop
    · cases body <;> first | exact guard | exact False.elim guard
    · exact uses_inst body _ 0 0 (fun _ _ => rfl) used
    · exact ne
    · rw [h.support_eq]; exact active
    · exact init
    · exact ih (h.entered p ty body)
  | choice dist scopeOk _ ih =>
    exact .choice dist scopeOk fun i => ih i (h.shifted _ _)

variable {p : Fin n → Bool} {ty : Refinement (Fin k)} {a : Arg k}
  {body : Global n L (k+1) (d+1)}

theorem Forms.restart_admits (ok : Forms Γ Δ (.loop p ty a body)) :
    Admits (bindData Γ p ty) (enter Δ p ty body) (shift Δ) (restart p ty body) Fin.succ := by
  constructor
  · intro r
    rw [live_enter]
    exact restart_support r body (fun i => (Δ i).live r) p ty
  · intro w η Ω Ψ tr vars i arg check
    have tracks : Tracks (η ∘ Fin.succ) id Δ Ψ := by
      intro u
      simpa only [shift, Param.reindex, reTy_comp] using vars u
    cases i using Fin.cases with
    | succ i =>
      apply Forms.call
      have e := tracks i
      simp only [id_eq, Param.reindex] at e
      rw [e]
      simpa only [enter, push_succ, shift, reTy_comp] using check
    | zero =>
      have renamed := ok.renamed ((Transport.succ _ p ty).trans tr) tracks
      simp only [rename] at renamed
      cases renamed with
      | loop guard used ne active _ inner =>
        have ident : liftRenaming (id : Fin d → Fin d) = id := by
          funext i; cases i using Fin.cases <;> rfl
        rw [ident] at guard used active inner
        exact .loop guard used ne active
          (by simpa only [enter, push_zero, reTy_comp] using check) inner

/-- G-Rec adds the old parameter to the symbolic world. Each call now
    starts a fresh copy of its declaration with its own typed update. -/
theorem Forms.unfolded (ok : Forms Γ Δ (.loop p ty a body)) :
    Forms (bindData Γ p ty) (shift Δ) (unfold p ty body) := by
  have sub := ok.restart_admits
  cases ok with
  | loop _ _ _ _ _ inner => exact inner.instantiated sub

end Mpst.Refinement.Recursive
