import Mpst.Refinement.Recursive.Control

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k d w t m j : Nat} {L : Type}

/-- A bound on the silent prefixes and binders before a visible offer.
    There is no rule for a bare call. -/
inductive Ready : {k d : Nat} → Nat → Local n L k d → Prop where
  | act {k d m b : Nat} {dir p ls ty} {next : Fin (m+1) → Local n L (k+1) d} :
      Ready (b+1) (.choice (.act dir p) ls ty next)
  | skip {k d m b : Nat} {ls ty} {next : Fin (m+1) → Local n L (k+1) d} :
      (∀ i, Ready b (next i)) → Ready (b+1) (.choice .sum ls ty next)
  | loop {k d b : Nat} {p ty a} {body : Local n L (k+1) (d+1)} :
      Ready b body → Ready (b+1) (.loop p ty a body)

variable {b : Nat} {x : Local n L k d} {y : Local n L w d}

theorem Ready.mono (h : Ready b x) {a : Nat} (le : b ≤ a) : Ready a x := by
  induction h generalizing a with
  | act => cases a with | zero => omega | succ => exact .act
  | skip _ ih =>
    cases a with
    | zero => omega
    | succ => exact .skip fun i => ih i (by omega)
  | loop _ ih =>
    cases a with
    | zero => omega
    | succ => exact .loop (ih (by omega))

theorem Ready.subst (h : Ready b x) (δ : LSub n L j d t) (ρ : Fin j → Fin k) :
    Ready b (inst δ ρ x) := by
  induction h generalizing t with
  | act => exact .act
  | skip _ ih => exact .skip fun i => ih i _ _
  | loop _ ih => exact .loop (ih _ _)

private theorem uniformBound {P : Fin m → Nat → Prop} (h : ∀ i, ∃ b, P i b)
    (mono : ∀ i b a, P i b → b ≤ a → P i a) : ∃ b, ∀ i, P i b := by
  induction m with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (P := fun i => P i.succ) (fun i => h i.succ) (fun i => mono i.succ)
    refine ⟨max a b, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact mono _ _ _ ha (by omega)
    | succ i => exact mono _ _ _ (hb i) (by omega)

theorem Compatible.ready (h : Compatible x y) : ∃ b, Ready b x := by
  induction h with
  | recv => exact ⟨1, .act⟩
  | right _ ih => exact ih 0
  | left _ ih =>
    obtain ⟨b, hb⟩ := uniformBound ih (fun _ _ _ h e => h.mono e)
    exact ⟨b+1, .skip hb⟩

theorem ready {r : Fin n} (g : Global n L k d) (env known : Fin d → Bool)
    (live : occurs r (fun _ => false) g = true) (good : Good (candidate r env known g)) :
    ∃ b, Ready b (candidate r env known g) := by
  have actual := occurs_mono r g (fun _ => false) env (by simp) live
  induction g with
  | stop | call => contradiction
  | @loop _ d p ty a body ih =>
    simp only [occurs] at actual live
    have same : push false (fun _ => false) = (fun _ => false : Fin (d+1) → Bool) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [same] at live
    simp only [candidate, actual, ↓reduceIte] at good ⊢
    cases good with
    | loop h =>
      obtain ⟨b, hb⟩ := ih _ _ live h (occurs_mono r body _ _ (by simp) live)
      exact ⟨b+1, .loop hb⟩
  | choice c ls ty next ih =>
    simp only [candidate, actual, ↓reduceIte] at good ⊢
    cases good with
    | choice _ sil all =>
      cases eq : Loop.guard r c with
      | act => exact ⟨1, .act⟩
      | sum =>
        have idle : Loop.active r c = false := by
          unfold Loop.guard at eq
          split at eq
          · contradiction
          · rename_i ns
            split at eq
            · contradiction
            · rename_i nr
              simp [Loop.active, ns, nr]
        simp only [occurs, idle, Bool.false_or, decide_eq_true_eq] at live
        obtain ⟨i, hi⟩ := live
        have paths (u) : ∃ b, Ready b (candidate r env known (next u)) := by
          by_cases e : u = i
          · subst u
            exact ih i _ _ hi (all i) (occurs_mono r _ _ _ (by simp) hi)
          · exact (sil eq u i e).ready
        obtain ⟨b, hb⟩ := uniformBound paths (fun _ _ _ h e => h.mono e)
        exact ⟨b+1, .skip hb⟩


variable {r : Fin n}

private theorem absentHead {u : Silent.Protocol (Fin n) L Base} {c l s f rest}
    (e : Term.Exposes u (.branch c l s f rest)) (g : Global n L k 0)
    (eq : u = erase g) (no : occurs r Fin.elim0 g = false) :
    Silent.Outside r c ∧ ∀ {a t v}, Branches.Selects a t v (.cons l s f rest) →
      ∃ (j : Nat) (h : Global n L j 0), v = erase h ∧ occurs r Fin.elim0 h = false := by
  generalize eh : Term.branch c l s f rest = z at e
  induction e generalizing k with
  | «end» => cases eh
  | branch =>
    cases eh
    cases g with
    | call i => exact Fin.elim0 i
    | stop | loop => cases eq
    | choice c ls ty next =>
      simp only [erase, node] at eq
      cases eq
      simp [occurs, Loop.active] at no
      refine ⟨no.1, ?_⟩
      intro a t v sel
      obtain ⟨i, _, _, rfl⟩ := menu_index ls (fun i => (ty i).base) (fun i => erase (next i)) sel
      exact ⟨_, _, rfl, no.2 i⟩
  | unfold _ ih =>
    cases g with
    | call i => exact Fin.elim0 i
    | stop | choice => cases eq
    | loop p ty a body =>
      simp only [erase] at eq
      cases eq
      exact ih (unfold p ty body) (erase_unfold p ty body).symm
        ((occurs_unfold r body Fin.elim0 p ty a).trans no) eh

theorem absent (g : Global n L k 0) (no : occurs r Fin.elim0 g = false) :
    ¬ Silent.Occurs r (erase g) := by
  intro occ
  generalize eq : erase g = u at occ
  induction occ generalizing k with
  | here hd active =>
    cases hd with | branch e => exact active (absentHead e g eq.symm no).1
  | later hd sel _ ih =>
    cases hd with
    | branch e =>
      obtain ⟨_, h, he, hn⟩ := (absentHead e g eq.symm no).2 sel
      exact ih h hn he.symm

/-- A projection closed in recursion variables has a finite frontier
    whenever its role participates. -/
theorem Projects.ready {g : Global n L k 0} {a : Local n L k 0}
    (pr : Projects r Fin.elim0 Fin.elim0 g a) (live : occurs r Fin.elim0 g = true) :
    ∃ b, Ready b a := by
  obtain ⟨rfl, good⟩ := pr
  rw [show (Fin.elim0 : Fin 0 → Bool) = fun _ => false from funext fun i => Fin.elim0 i] at live
  exact Recursive.ready g Fin.elim0 Fin.elim0 live good

theorem Ready.visible {x : Local n L k 0} (h : Ready b x) : Silent.Productive (erase x) := by
  induction b generalizing k with
  | zero => cases h
  | succ b ih =>
    cases h with
    | act => exact ⟨_, _, _, _, _, .act .branch .here⟩
    | @skip _ _ _ _ ls ty next all =>
      obtain ⟨_, _, _, _, _, v⟩ := ih (all 0)
      exact ⟨_, _, _, _, _, .pre (.skip .branch .here) v⟩
    | @loop _ _ _ p ty a body inner =>
      have ready : Ready b (unfold p ty body) := inner.subst _ _
      obtain ⟨d, q, l, s, y, v⟩ := ih ready
      rw [erase_unfold] at v
      refine ⟨d, q, l, s, y, ?_⟩
      cases v with
      | act hd sel => exact .act (.unfold hd) sel
      | pre pre step =>
        cases pre with | skip hd sel => exact .pre (.skip (.unfold hd) sel) step

end Mpst.Refinement.Recursive
