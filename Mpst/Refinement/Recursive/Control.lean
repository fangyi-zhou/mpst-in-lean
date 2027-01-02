import Mpst.Refinement.Recursive.Formation

namespace Mpst.Refinement.Recursive
open Scoped

variable {C K L : Type} {k d m w t j : Nat}

def menu : {m : Nat} → (Fin m → L) → (Fin m → Base) →
    (Fin m → Term C L Base d) → Branches C L Base d
  | 0, _, _, _ => .nil
  | _+1, ls, sorts, f => .cons (ls 0) [sorts 0] (f 0)
      (menu (ls ∘ Fin.succ) (sorts ∘ Fin.succ) (f ∘ Fin.succ))

def node (c : C) (ls : Fin (m+1) → L) (sorts : Fin (m+1) → Base)
    (f : Fin (m+1) → Term C L Base d) : Term C L Base d :=
  .branch c (ls 0) [sorts 0] (f 0) (menu (ls ∘ Fin.succ) (sorts ∘ Fin.succ) (f ∘ Fin.succ))

/-- Keep the choice guard (including ∑), labels and payload sorts. -/
def erase : {k d : Nat} → Tree C K L k d → Term C L Base d
  | _, _, .stop => .end
  | _, _, .call i _ => .var i
  | _, _, .loop _ _ _ body => .mu (erase body)
  | _, _, .choice c ls ty next => node c ls (fun i => (ty i).base) (fun i => erase (next i))

variable (ls : Fin m → L) (sorts : Fin m → Base) (f : Fin m → Term C L Base d)

theorem menu_rename (θ : Fin d → Fin t) :
    (menu ls sorts f).rename θ = menu ls sorts (fun i => (f i).rename θ) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [menu, Branches.rename, ih, Function.comp_def]

theorem menu_subst (δ : Fin d → Term C L Base t) :
    (menu ls sorts f).substitute δ = menu ls sorts (fun i => (f i).substitute δ) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [menu, Branches.substitute, ih, Function.comp_def]

theorem erase_rename (g : Tree C K L k d) (ρ : Fin k → Fin w) (θ : Fin d → Fin t) :
    erase (rename ρ θ g) = (erase g).rename θ := by
  induction g generalizing w t with
  | stop | call => rfl
  | loop _ _ _ _ ih => simp only [rename, erase, Term.rename, ih]
  | choice _ _ _ _ ih =>
    simp only [rename, erase, node, Term.rename, menu_rename, Function.comp_def, ih, reTy]

def Erases (σ : Sub C K L j d t) (δ : Fin d → Term C L Base t) :=
  ∀ {w} (ρ : Fin j → Fin w) i a, erase (σ ρ i a) = δ i

theorem Erases.lifted {σ : Sub C K L j d t} {δ : Fin d → Term C L Base t}
    (h : Erases σ δ) : Erases (lift σ) (liftSubstitution δ) := by
  intro w ρ i a
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [lift, Fin.cases_succ, erase_rename, h ρ i a, liftSubstitution_succ]

theorem erase_inst (g : Tree C K L k d) (ρ : Fin j → Fin k)
    {σ : Sub C K L j d t} {δ : Fin d → Term C L Base t} (h : Erases σ δ) :
    erase (inst σ ρ g) = (erase g).substitute δ := by
  induction g generalizing t with
  | stop => rfl
  | call => exact h _ _ _
  | loop _ _ _ _ ih => simp only [inst, erase, Term.substitute, ih _ h.lifted]
  | choice _ _ _ _ ih =>
    simp only [inst, erase, node, Term.substitute, menu_subst,
      fun i => ih i (Fin.succ ∘ ρ) h]
    <;> rfl

theorem erase_unfold (p : K) (ty : Refinement (Fin k)) (body : Tree C K L (k+1) (d+1)) :
    erase (unfold p ty body) = (erase body).unfold := by
  unfold unfold Term.unfold
  apply erase_inst
  intro w ρ i a
  cases i using Fin.cases with
  | zero => simp only [restart, Fin.cases_zero, erase, erase_rename, Term.rename_id]
  | succ => rfl


theorem menu_pick (i : Fin m) : Branches.Selects (ls i) [sorts i] (f i) (menu ls sorts f) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact .here
    | succ i => exact .there (ih (ls ∘ Fin.succ) (sorts ∘ Fin.succ) (f ∘ Fin.succ) i)

theorem menu_index {l s x} (h : Branches.Selects l s x (menu ls sorts f)) :
    ∃ i, l = ls i ∧ s = [sorts i] ∧ x = f i := by
  induction m with
  | zero => cases h
  | succ m ih =>
    rw [menu] at h
    cases h with
    | here => exact ⟨0, rfl, rfl, rfl⟩
    | there h =>
      obtain ⟨i, e⟩ := ih _ _ _ h
      exact ⟨i.succ, e⟩

theorem menu_labels : (menu ls sorts f).labels = List.ofFn ls := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [menu, Branches.labels, ih, List.ofFn_succ, Function.comp_def]

theorem menu_nodup (dist : ∀ i j, ls i = ls j → i = j) :
    (menu ls sorts f).labels.Nodup := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [menu, Branches.labels, List.nodup_cons]
    refine ⟨?_, ih _ _ _ (fun i j e => Fin.succ_inj.mp (dist i.succ j.succ e))⟩
    rw [menu_labels, List.mem_ofFn]
    rintro ⟨i, eq⟩
    exact Fin.succ_ne_zero i (dist i.succ 0 eq)

variable {n : Nat} {r : Fin n}

theorem Compatible.silent {x : Local n L k 0} {y : Local n L w 0}
    (h : Compatible x y) : Silent.Compatible (erase x) (erase y) := by
  induction h with
  | @recv _ _ _ _ _ ls rs ty ty' next more apart =>
    intro d p l s u e q b t v a z
    obtain ⟨rfl, rfl, pick⟩ := a.at_act .branch
    obtain ⟨rfl, rfl, pick'⟩ := z.at_act .branch
    obtain ⟨i, rfl, _⟩ := menu_index ls (fun i => (ty i).base) (fun i => erase (next i)) pick
    obtain ⟨j, rfl, _⟩ := menu_index rs (fun i => (ty' i).base) (fun i => erase (more i)) pick'
    exact ⟨rfl, rfl, rfl, apart i j⟩
  | @left _ _ _ ls ty next _ _ ih =>
    intro d p l s u e q b t v a z
    obtain ⟨_, _, _, pick, step⟩ := a.at_sum .branch
    obtain ⟨i, _, _, rfl⟩ := menu_index ls (fun i => (ty i).base) (fun i => erase (next i)) pick
    exact ih i step z
  | @right _ _ _ ls ty next _ _ ih =>
    intro d p l s u e q b t v a z
    obtain ⟨_, _, _, pick, step⟩ := z.at_sum .branch
    obtain ⟨i, _, _, rfl⟩ := menu_index ls (fun i => (ty i).base) (fun i => erase (next i)) pick
    exact ih i a step

end Mpst.Refinement.Recursive
