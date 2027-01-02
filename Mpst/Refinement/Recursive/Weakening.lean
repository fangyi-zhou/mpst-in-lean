import Mpst.Refinement.Recursive.Formation

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k d w t j a : Nat} {L X Y Z : Type} {b : Base}

theorem rename_comp (e : Expr X b) (f : X → Y) (g : Y → Z) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e <;> simp_all [Expr.rename]

private theorem identity (e : Expr X b) : e.rename id = e := by
  induction e <;> simp_all [Expr.rename]

theorem reTy_comp (ρ : Fin k → Fin w) (π : Fin w → Fin j) (ty : Refinement (Fin k)) :
    reTy π (reTy ρ ty) = reTy (π ∘ ρ) ty := by
  unfold reTy
  simp only [rename_comp]
  have e : Option.map π ∘ Option.map ρ = Option.map (π ∘ ρ) := by
    funext x; cases x <;> rfl
  rw [e]

@[simp] theorem reTy_id (ty : Refinement (Fin k)) : reTy id ty = ty := by
  have e : Option.map (id : Fin k → Fin k) = id := by funext x; cases x <;> rfl
  simp only [reTy, e, identity]

theorem reTy_lift (ρ : Fin k → Fin w) (ty : Refinement (Fin k)) :
    reTy (liftRenaming ρ) (reTy Fin.succ ty) = reTy Fin.succ (reTy ρ ty) := by
  rw [reTy_comp, reTy_comp]
  rfl

variable {Γ : World n (Fin k)} {Ω : World n (Fin w)} {Ξ : World n (Fin j)}
  {ρ : Fin k → Fin w} {π : Fin w → Fin j}

def Transport (ρ : Fin k → Fin w) (Γ : World n (Fin k)) (Ω : World n (Fin w)) :=
  ∀ e ∈ Γ, (⟨ρ e.name, reTy ρ e.ty, e.mode⟩ : Entry _ _ _) ∈ Ω

theorem Transport.refl (Γ : World n (Fin k)) : Transport id Γ Γ := by
  intro e mem; simpa using mem

theorem Transport.trans (h : Transport ρ Γ Ω) (f : Transport π Ω Ξ) :
    Transport (π ∘ ρ) Γ Ξ := by
  intro e mem
  simpa only [reTy_comp, Function.comp_apply] using f _ (h e mem)

theorem Transport.succ (Γ : World n (Fin k)) (p ty) :
    Transport Fin.succ Γ (bindData Γ p ty) := by
  intro e mem
  exact List.mem_append_left _ (List.mem_map.mpr ⟨e, mem, rfl⟩)

theorem Transport.lifted (h : Transport ρ Γ Ω) (p ty) :
    Transport (liftRenaming ρ) (bindData Γ p ty) (bindData Ω p (reTy ρ ty)) := by
  intro e mem
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp m
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h v hv, by simp [reTy_lift]⟩)
  · obtain rfl := List.mem_singleton.mp m
    simp [bindData, reTy_lift]

theorem Transport.localEntry (h : Transport ρ Γ Ω) (r : Fin n) :
    ∀ e ∈ project r Γ, (⟨ρ e.name, reTy ρ e.ty, e.mode⟩ : Entry _ _ _) ∈ project r Ω := by
  intro e mem
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨_, h v hv, rfl⟩

theorem Transport.pred (h : Transport ρ Γ Ω) (r : Fin n) {p}
    (ok : ScopedPred (project r Γ) b p) :
    ScopedPred (project r Ω) b (p.rename (Option.map ρ)) := by
  apply (Expr.all_rename _ _ _).mpr
  apply Expr.mono ok
  rintro (_ | x) s v
  · exact v
  · obtain ⟨ty, eq, mem⟩ := v
    obtain ⟨e, he, same⟩ := List.mem_map.mp mem
    cases same
    exact ⟨_, eq, List.mem_map.mpr ⟨_, h.localEntry r _ he, rfl⟩⟩

private theorem eval_pred (ρ : Fin k → Fin w) (p : Expr (Option (Fin k)) .bool)
    (η : Env (Fin w)) (v : Value b) :
    (p.rename (Option.map ρ)).eval (bind η v) = p.eval (bind (η ∘ ρ) v) := by
  rw [Expr.eval_rename]
  congr 1
  funext x s; cases x <;> rfl

theorem Transport.typed (h : Transport ρ Γ Ω) (r : Fin n) {e : Expr (Fin k) b} {p}
    (ok : Typed (project r Γ) e p) :
    Typed (project r Ω) (e.rename ρ) (p.rename (Option.map ρ)) := by
  refine ⟨(Expr.all_rename _ _ _).mpr ?_, h.pred r ok.wf, ?_⟩
  · apply Expr.mono ok.reads
    rintro x s ⟨ty, eq, mem⟩
    exact ⟨reTy ρ ty, eq, h.localEntry r _ mem⟩
  · intro η models
    rw [eval_pred, Expr.eval_rename]
    apply ok.valid
    intro a mem
    exact (eval_pred ρ a.ty.pred η (η (ρ a.name) a.ty.base)).symm.trans
      (models _ (h.localEntry r a mem))

theorem Transport.arg (h : Transport ρ Γ Ω) {p ty arg} (ok : ChecksArg Γ p ty arg) :
    ChecksArg Ω p (reTy ρ ty) (reArg ρ arg) := by
  cases ok with
  | intro e typed => exact .intro (ty := reTy ρ ty) (e.rename ρ) fun r knows => h.typed r (typed r knows)


variable {Δ : Params n k d} {Φ : Params n w t} {θ : Fin d → Fin t}

def Param.reindex (ρ : Fin k → Fin w) (v : Param n k) : Param n w :=
  { v with ty := reTy ρ v.ty }

def Tracks (ρ : Fin k → Fin w) (θ : Fin d → Fin t) (Δ : Params n k d)
    (Φ : Params n w t) := ∀ i, Φ (θ i) = (Δ i).reindex ρ

theorem Tracks.shifted (h : Tracks ρ θ Δ Φ) :
    Tracks (liftRenaming ρ) θ (shift Δ) (shift Φ) := by
  intro i
  simp only [shift, h i, Param.reindex, reTy_lift]

theorem Tracks.support_eq (h : Tracks ρ θ Δ Φ) (body : Global n L (k+1) (d+1)) :
    support Φ (rename (liftRenaming ρ) (liftRenaming θ) body) = support Δ body := by
  funext r
  apply occurs_rename
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [h i, Param.reindex]

theorem Tracks.entered (h : Tracks ρ θ Δ Φ) (p ty) (body : Global n L (k+1) (d+1)) :
    Tracks (liftRenaming ρ) (liftRenaming θ) (enter Δ p ty body)
      (enter Φ p (reTy ρ ty) (rename (liftRenaming ρ) (liftRenaming θ) body)) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [enter, Param.reindex, reTy_lift, h.support_eq]
  | succ i => exact h.shifted i

theorem uses_rename (g : Global n L k d) (ρ : Fin k → Fin w) (θ : Fin d → Fin t)
    (i : Fin d) (h : uses g i = true) : uses (rename ρ θ g) (θ i) = true := by
  induction g generalizing w t with
  | stop => contradiction
  | call => simp [uses] at h; simp [rename, uses, h]
  | loop _ _ _ _ ih => exact ih _ (liftRenaming θ) i.succ h
  | choice _ _ _ _ ih =>
    simp only [rename, uses, decide_eq_true_eq] at h ⊢
    obtain ⟨u, hu⟩ := h
    exact ⟨u, ih u _ _ _ hu⟩

theorem Forms.renamed {g : Global n L k d} (ok : Forms Γ Δ g)
    (h : Transport ρ Γ Ω) (vars : Tracks ρ θ Δ Φ) : Forms Ω Φ (rename ρ θ g) := by
  induction ok generalizing w t with
  | stop => exact .stop
  | @call _ _ _ _ i _ arg =>
    apply Forms.call
    rw [vars i]
    exact h.arg arg
  | @loop _ _ _ _ p ty _ body guard used ne active init _ ih =>
    apply Forms.loop
    · cases body <;> exact guard
    · exact uses_rename body _ (liftRenaming θ) 0 used
    · exact ne
    · rw [vars.support_eq]; exact active
    · exact h.arg init
    · exact ih (h.lifted p ty) (vars.entered p ty body)
  | choice dist scopeOk _ ih =>
    exact .choice dist (fun i r => h.pred r (scopeOk i r))
      (fun i => ih i (h.lifted _ _) vars.shifted)

end Mpst.Refinement.Recursive
