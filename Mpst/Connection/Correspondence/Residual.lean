import Mpst.Connection.Core.Role

namespace Mpst.Connection.Choreography

variable {n d : Nat} {L : Type} {r : Fin n} {δ : Fin d → Bool}
  {a b : Interaction n L} {g u : Global n L d} {bs : Alternatives n L d}
  {α : Fin n → Bool} {p : Port n L} {v t : Local n L d}
  {x y : Local n L 0} {τ : Fin d → Local n L 0} {σ : Fin d → Global n L 0}
  {src : Global n L 0}

/-- A residual is an open projection with its closing environments.
    Before a local action the current endpoint also represents every
    unguarded jump, even if the merge omitted that jump. -/
inductive Residual (r : Fin n) : Global n L 0 → Local n L 0 → Prop where
  | frame {d : Nat} {g : Global n L d} {δ : Fin d → Bool} {α : Fin n → Bool} {t : Local n L d} {x : Local n L 0} (σ : Fin d → Global n L 0) (τ : Fin d → Local n L 0)
      (en : enabled α g) (proj : projectAt r δ g = some t)
      (fit : FitsControl (α r) δ τ t x)
      (bound : ∀ i, Residual r (σ i) (τ i))
      (silent : ∀ i, δ i → ∀ z, Same x z → Residual r (σ i) z) :
      Residual r (g.substitute σ) x

theorem Residual.change (h : Residual r src x) (eq : Same x y) : Residual r src y := by
  cases h with
  | frame σ τ en proj fit bound silent =>
    exact .frame σ τ en proj (fit.change eq) bound
      (fun i hi z e => silent i hi z (eq.trans e))

theorem residual_root [DecidableEq L] (ok : project src r = some x) : Residual r src x := by
  unfold project BinderPolicy.project at ok
  split at ok
  · contradiction
  rename_i h
  simp at h
  obtain ⟨t,hp,ht⟩ := Option.bind_eq_some_iff.mp ok
  split at ht <;> cases ht
  have f : FitsControl true (fun _ : Fin 0 => false) Fin.elim0 x x :=
    .inl (by rw [Scoped.Term.substitute_closed]; exact Same.refl _)
  simpa using Residual.frame Fin.elim0 Fin.elim0 h.2 hp f
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

def Front (r : Fin n) (src : Global n L 0) (x : Local n L 0) :=
  ∃ (d : Nat) (g : Global n L d) (α : Fin n → Bool) (δ : Fin d → Bool)
    (σ : Fin d → Global n L 0) (τ : Fin d → Local n L 0) (t : Local n L d),
    src = g.substitute σ ∧ (∀ i, g ≠ .var i) ∧ enabled α g ∧ projectAt r δ g = some t ∧
    FitsControl (α r) δ τ t x ∧ (∀ i, Residual r (σ i) (τ i)) ∧
    (∀ i, δ i → ∀ z, Same x z → Residual r (σ i) z)

theorem Front.change (h : Front r src x) (eq : Same x y) : Front r src y := by
  obtain ⟨d,g,α,δ,σ,τ,t,e,nonvar,en,proj,fit,bound,silent⟩ := h
  exact ⟨d,g,α,δ,σ,τ,t,e,nonvar,en,proj,fit.change eq,bound,
    fun i hi z e => silent i hi z (eq.trans e)⟩

theorem Residual.front (h : Residual r src x) : Front r src x := by
  induction h with
  | @frame d g δ α t x σ τ en proj fit bound silent ih is =>
    by_cases var : ∃ i, g = .var i
    · obtain ⟨i,rfl⟩ := var
      cases proj
      rcases fit with same | ⟨_,_,_,(eq | ⟨j,eq,hj⟩) | ⟨_,_,eq,_⟩⟩
      · exact (ih i).change same
      · contradiction
      · cases eq; exact is _ hj _ (Same.refl _)
      · contradiction
    exact ⟨_,_,_,_,_,_,_,rfl,fun i e => var ⟨i,e⟩,en,proj,fit,bound,silent⟩

theorem FitsControl.openBinder {active} {body : Local n L (d+1)}
    (fit : FitsControl active δ τ (BinderPolicy.preserve.close body) x) :
    ∃ z, Same x z ∧ FitsControl active (Fin.cases true δ) (Fin.cases z τ) body x := by
  rcases fit with same | ⟨off,wait,uni,keep⟩
  · refine ⟨_, Same.symm same, .inl ?_⟩
    intro p y
    exact (BinderPolicy.close_step body τ).symm.trans (@same p y)
  refine ⟨x, Same.refl _, .inr ⟨off,wait,uni,.inl ?_⟩⟩
  cases body with
  | «end» => exact .inl rfl
  | var i =>
    cases i using Fin.cases with
    | zero => exact .inr ⟨_,rfl,rfl⟩
    | succ j =>
      simp [BinderPolicy.close, Dropped] at keep
      exact .inr ⟨_,rfl,by simpa using keep⟩
  | _ => simp [BinderPolicy.close, Dropped] at keep

theorem Residual.unfold {body : Global n L 1} (h : Residual r (.mu body) x) :
    Residual r body.unfold x := by
  obtain ⟨d,g,α,δ,σ,τ,t,eq,nv,en,proj,fit,bound,silent⟩ := h.front
  cases g with
  | var i => exact False.elim (nv i rfl)
  | «end» | branch => contradiction
  | mu b =>
    simp only [Scoped.Term.substitute, Scoped.Term.mu.injEq] at eq
    subst body
    obtain ⟨u,hu,e⟩ := Option.bind_eq_some_iff.mp proj
    cases e
    obtain ⟨z,ez,f⟩ := fit.openBinder
    rw [Scoped.Term.unfold_liftSubstitution]
    refine .frame _ (Fin.cases z τ) (α := α) en hu f ?_ ?_
    · intro i; cases i using Fin.cases with
      | zero => exact h.change ez
      | succ j => exact bound j
    intro i; cases i using Fin.cases with
    | zero => exact fun _ _ e => h.change e
    | succ j => exact silent j

variable {args : List Empty} {w : Global n L 0} {us : Alternatives n L 0}

theorem Residual.menu (h : Residual r (.branch () a args w us) x) :
    ∃ (d : Nat) (g : Global n L d) (bs : Alternatives n L d) (α : Fin n → Bool) (δ : Fin d → Bool)
      (σ : Fin d → Global n L 0) (τ : Fin d → Local n L 0) (t : Local n L d),
      args = [] ∧ w = g.substitute σ ∧ us = bs.substitute σ ∧
      enabled α (.branch () a [] g bs) ∧ projectAt r δ (.branch () a [] g bs) = some t ∧
      FitsControl (α r) δ τ t x ∧ (∀ i, Residual r (σ i) (τ i)) ∧
      (∀ i, δ i → ∀ z, Same x z → Residual r (σ i) z) := by
  obtain ⟨d,g,α,δ,σ,τ,t,eq,nv,en,proj,fit,bound,silent⟩ := h.front
  cases g with
  | var i => exact False.elim (nv i rfl)
  | «end» | mu => contradiction
  | branch s b sorts u bs =>
    cases s; cases sorts with
    | cons z _ => cases z
    | nil =>
      cases eq
      exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,en,proj,fit,bound,silent⟩

def Follows (r : Fin n) (x : Local n L 0) (b : Interaction n L) (y : Local n L 0) :=
  match b.port r with
  | none => x = y
  | some p => LocalStep p x y

theorem Residual.follow {dest : Global n L 0} (h : Residual r (.branch () a args w us) x)
    (sel : Scoped.Branches.Selects b [] dest (.cons a args w us)) :
    ∃ y, Follows r x b y ∧ Residual r dest y := by
  obtain ⟨d,g,bs,α,δ,σ,τ,t,rfl,rfl,rfl,en,proj,fit,bound,silent⟩ := h.menu
  obtain ⟨u,pos,rfl⟩ := unsubst_select (ts := .cons a [] g bs) (env := σ) sel
  have ok := legal en pos
  obtain ⟨ts,hts,shape⟩ := projected_menu proj
  obtain ⟨v,mem,arm⟩ := (alternatives hts).1 pos
  unfold Arm prefixAt at arm
  cases e : b.port r with
  | none =>
    rw [e] at arm
    exact ⟨x, by simp [Follows,e], .frame σ τ ok.more arm (fit.skip en proj pos e arm) bound silent⟩
  | some p =>
    rw [e] at arm
    obtain ⟨l,hl,eq⟩ := Option.bind_eq_some_iff.mp arm
    cases eq
    have hd : Head t p l := by
      rcases shape with same | ⟨kept,_⟩
      · rw [← same _ mem]; exact Scoped.Branches.Selects.here
      rcases kept _ mem with (bad | ⟨_,bad,_⟩) | ⟨_,_,eq,step⟩
      · contradiction
      · contradiction
      cases eq; exact step
    exact ⟨_, by simpa [Follows,e] using fit.head hd,
      .frame σ τ ok.more hl (.inl (Same.refl _)) bound (by simp)⟩

theorem Residual.route {w} (h : Residual r src x) (path : Route src w) :
    ∃ y, Run LocalStep (view r w) x y := by
  induction path generalizing x with
  | stop => exact ⟨_,.empty⟩
  | unfold _ ih => exact ih h.unfold
  | @choose b _ _ _ _ _ _ sel _ ih =>
    obtain ⟨y,step,more⟩ := h.follow sel
    obtain ⟨z,tail⟩ := ih more
    unfold Follows at step
    refine ⟨z,?_⟩
    unfold view
    rw [List.filterMap_cons]
    split at step <;> rename_i eq <;> rw [eq]
    · exact step.symm ▸ tail
    · exact .cons step tail

theorem forward_of_projection [DecidableEq L] {ls : Family n L}
    (proj : ∀ r, project src r = some (ls r)) (k : Capacity) : Forward src ls k := by
  apply (forward_iff_of_distinct (fun r => (project_valid (proj r)).2)).mpr
  rintro es q _ ⟨w,path,fits⟩ r
  obtain ⟨y,run⟩ := (residual_root (proj r)).route path
  obtain ⟨tail,eq⟩ := fits r
  rw [← eq] at run
  obtain ⟨v,pre,_⟩ := Run.split_append (observed r es) run
  exact ⟨v,pre⟩

theorem projected_forward [DecidableEq L] {ls : Family n L}
    (ok : compile src = some (endpoints ls)) (k : Capacity) : Forward src ls k :=
  forward_of_projection (compile_iff.mp ok).2.2 k

end Mpst.Connection.Choreography
