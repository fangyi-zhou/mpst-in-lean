import Mpst.Refinement.Recursive.Projection

namespace Mpst.Refinement.Recursive

variable {n k d j w t m : Nat} {L : Type}

/-- Chapter 3, Definition 3.18. Peeling a silent sum on one side
    increases only that side's data scope. -/
inductive Compatible : {k w : Nat} → Local n L k d → Local n L w d → Prop where
  | recv {k w m j : Nat} {p : Fin n} {ls : Fin (m+1) → L} {rs : Fin (j+1) → L}
      {ty ty' next more} (apart : ∀ i u, ls i ≠ rs u) :
      Compatible (k := k) (w := w)
        (.choice (.act .receive p) ls ty next) (.choice (.act .receive p) rs ty' more)
  | left {k w m : Nat} {ls : Fin (m+1) → L} {ty} {next : Fin (m+1) → Local n L (k+1) d}
      {y : Local n L w d} (all : ∀ i, Compatible (next i) y) :
      Compatible (.choice .sum ls ty next) y
  | right {k w m : Nat} {ls : Fin (m+1) → L} {ty} {next : Fin (m+1) → Local n L (w+1) d}
      {x : Local n L k d} (all : ∀ i, Compatible x (next i)) :
      Compatible x (.choice .sum ls ty next)

variable {x : Local n L k d} {y : Local n L w d}

theorem Compatible.ne_stop (h : Compatible x y) : x ≠ .stop := by
  induction h with
  | right _ ih => exact ih 0
  | _ => intro e; cases e

theorem Compatible.renamed {a b : Nat} (h : Compatible x y)
    (ρ : Fin k → Fin a) (π : Fin w → Fin b) (θ : Fin d → Fin t) :
    Compatible (rename ρ θ x) (rename π θ y) := by
  induction h generalizing a b with
  | recv apart => exact .recv apart
  | left _ ih => exact .left fun i => ih i _ _
  | right _ ih => exact .right fun i => ih i _ _

theorem Compatible.subst (h : Compatible x y) (δ : LSub n L j d t)
    (ρ : Fin j → Fin k) (π : Fin j → Fin w) :
    Compatible (inst δ ρ x) (inst δ π y) := by
  induction h with
  | recv apart => exact .recv apart
  | left _ ih => exact .left fun i => ih i _ _
  | right _ ih => exact .right fun i => ih i _ _

/-- Structural checks only. Argument typing and guardedness are separate. -/
inductive Good : {k d : Nat} → Local n L k d → Prop where
  | stop {k d : Nat} : Good (k := k) (d := d) .stop
  | call {k d : Nat} {i : Fin d} {a : Arg k} : Good (.call i a)
  | loop {k d : Nat} {p ty a} {body : Local n L (k+1) (d+1)} :
      Good body → Good (.loop p ty a body)
  | choice {k d m : Nat} {c : Silent.Guard (Fin n)} {ls : Fin (m+1) → L} {ty} {next : Fin (m+1) → Local n L (k+1) d}
      (distinct : ∀ i u, ls i = ls u → i = u)
      (silent : c = .sum → ∀ i u, i ≠ u → Compatible (next i) (next u))
      (all : ∀ i, Good (next i)) : Good (.choice c ls ty next)

theorem Good.renamed (h : Good x) (ρ : Fin k → Fin w) (θ : Fin d → Fin t) :
    Good (rename ρ θ x) := by
  induction h generalizing w t with
  | stop => exact .stop
  | call => exact .call
  | loop _ ih => exact .loop (ih _ _)
  | choice dist sil _ ih =>
    exact .choice dist (fun e i u ne => (sil e i u ne).renamed _ _ _) (fun i => ih i _ _)

def Valid (δ : LSub n L j d t) := ∀ {w} (ρ : Fin j → Fin w) i a, Good (δ ρ i a)

theorem Valid.lifted {δ : LSub n L j d t} (h : Valid δ) : Valid (lift δ) := by
  intro w ρ i a
  cases i using Fin.cases with
  | zero => exact .call
  | succ i => exact (h ρ i a).renamed id Fin.succ

theorem Good.subst {δ : LSub n L j d t} (h : Good x) (ρ : Fin j → Fin k)
    (v : Valid δ) : Good (inst δ ρ x) := by
  induction h generalizing t with
  | stop => exact .stop
  | call => exact v _ _ _
  | loop _ ih => exact .loop (ih _ v.lifted)
  | choice dist sil _ ih =>
    exact .choice dist (fun e i u ne => (sil e i u ne).subst δ _ _) (fun i => ih i _ v)

theorem Good.unfolded {body : Local n L (k+1) (d+1)} (h : Good body)
    (p : Bool) (ty : Refinement (Fin k)) : Good (unfold p ty body) := by
  apply h.subst
  intro w ρ i a
  cases i using Fin.cases with
  | zero => exact .loop (h.renamed _ _)
  | succ => exact .call

variable {r : Fin n} {env known : Fin d → Bool}

def Projects (r : Fin n) (env known : Fin d → Bool) (g : Global n L k d)
    (l : Local n L k d) := candidate r env known g = l ∧ Good l

theorem Projects.instantiated {g : Global n L k d} {out facts : Fin t → Bool}
    {σ : GSub n L j d t} {δ : LSub n L j d t} (h : Projects r env known g x)
    (ρ : Fin j → Fin k) (matchSub : Matches r env known out facts σ δ) (v : Valid δ) :
    Projects r out facts (inst σ ρ g) (inst δ ρ x) :=
  ⟨by rw [candidate_inst g ρ matchSub, h.1], h.2.subst ρ v⟩

/-- Common unfolding step after the participation test has retained the loop. -/
theorem Projects.unfold_live {p : Fin n → Bool} {ty : Refinement (Fin k)} {a : Arg k}
    {body : Global n L (k+1) (d+1)} (live : occurs r (push false env) body = true)
    (good : Good (.loop (p r) ty a (candidate r (push true env) (push (p r) known) body))) :
    Projects r env known (unfold p ty body)
      (unfold (p r) ty (candidate r (push true env) (push (p r) known) body)) := by
  cases good with
  | loop inner => exact ⟨candidate_unfold p ty body live, inner.unfolded _ _⟩

theorem Projects.unfolded {p : Fin n → Bool} {ty : Refinement (Fin k)} {a : Arg k}
    {body : Global n L (k+1) (d+1)} {localBody : Local n L (k+1) (d+1)}
    (h : Projects r env known (.loop p ty a body)
      (.loop (p r) ty (reveal (p r) a) localBody)) :
    Projects r env known (unfold p ty body) (unfold (p r) ty localBody) := by
  obtain ⟨eq, good⟩ := h
  simp only [candidate] at eq
  split at eq
  · rename_i live
    cases eq
    exact .unfold_live live good
  · cases eq

theorem Projects.absent {p : Fin n → Bool} {ty : Refinement (Fin k)} {a : Arg k}
    {body : Global n L (k+1) (d+1)}
    (h : Projects r env known (.loop p ty a body) .stop) :
    Projects r env known (unfold p ty body) .stop := by
  have eq := h.1
  cases live : occurs r (push false env) body with
  | true => simp [candidate, live] at eq
  | false => exact ⟨absent_unfold p ty body live, .stop⟩

/-- A bystander cannot project a choice where just some branches
    participate. The compatibility premises already exclude this case. -/
theorem Projects.no_mixed {c : Scoped.Channel (Fin n)} {ls : Fin (m+1) → L} {ty}
    {next : Fin (m+1) → Global n L (k+1) d}
    (h : Projects r env known (.choice c ls ty next) x) (idle : Loop.active r c = false)
    (i u : Fin (m+1)) (yes : occurs r env (next i) = true)
    (no : occurs r env (next u) = false) : False := by
  have ne : u ≠ i := by rintro rfl; simp [yes] at no
  have active : occurs r env (.choice c ls ty next) = true := by
    simp only [occurs, Bool.or_eq_true, decide_eq_true_eq]
    exact .inr ⟨i, yes⟩
  have guard : Loop.guard r c = .sum := by
    simp [Loop.active] at idle
    simp [Loop.guard, idle.1, idle.2]
  obtain ⟨rfl, good⟩ := h
  simp only [candidate, active, ↓reduceIte] at good
  cases good with
  | choice _ sil _ => exact (sil guard u i ne).ne_stop (candidate_absent _ no)

end Mpst.Refinement.Recursive
