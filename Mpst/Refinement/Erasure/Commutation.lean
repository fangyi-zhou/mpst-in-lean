import Mpst.Refinement.Erasure.Merge

namespace Mpst.Refinement.Recursive
open Scoped
namespace Basic

variable {n k d m : Nat} {L : Type} [DecidableEq L]

def combine (first : T n L d) : B n L d → Option (T n L d)
  | .nil => some first
  | .cons _ _ y ys => (combine y ys).bind (merge first)

def finish (guard : Silent.Guard (Fin n)) (l : L) (s : List Base) (x : T n L d) (xs : B n L d) :
    Option (T n L d) :=
  match guard with
  | .act dir p => some (.branch (dir,p) l s x xs)
  | .sum => combine x xs

mutual
  /-- Stage two. Drop each ∑ by merging its projected continuations. -/
  def collapse : {d : Nat} → S n L d → Option (T n L d)
    | _, .end => some .end
    | _, .var i => some (.var i)
    | _, .mu x => .mu <$> collapse x
    | _, .branch c l s x xs => do finish c l s (← collapse x) (← collapseAlts xs)

  def collapseAlts : {d : Nat} → Alts (Silent.Guard (Fin n)) L d → Option (B n L d)
    | _, .nil => some .nil
    | _, .cons l s x xs => do return .cons l s (← collapse x) (← collapseAlts xs)
end

/-- Repaired syntactic Chapter 2 projection. The input has only
    channels, base sorts, labels and recursion indices. -/
def project (r : Fin n) (env : Fin d → Bool) (g : G n L d) : Option (T n L d) :=
  collapse (mark r env g)

def eraseLocal (x : Local n L k d) := collapse (erase x)

private theorem combine_fold {f : Fin (m+1) → T n L d} {out} (h : Fold f out)
    (ls : Fin (m+1) → L) (sorts : Fin (m+1) → Base) :
    combine (f 0) (menu (ls ∘ Fin.succ) (sorts ∘ Fin.succ) (f ∘ Fin.succ)) = some out := by
  induction h with
  | one => rfl
  | more _ merged _ ih =>
    rw [menu, combine, ih (ls ∘ Fin.succ) (sorts ∘ Fin.succ)]
    exact merged

private theorem collapse_menu (ls : Fin m → L) (sorts : Fin m → Base)
    (x : Fin m → S n L d) (f : Fin m → T n L d) (h : ∀ i, collapse (x i) = some (f i)) :
    collapseAlts (menu ls sorts x) = some (menu ls sorts f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [menu, menu, collapseAlts, h 0, ih _ _ (x ∘ Fin.succ) (f ∘ Fin.succ) (fun i => h i.succ)]
    rfl

theorem Reduces.correct {x : Local n L k d} {out} (h : Reduces x out) :
    eraseLocal x = some out := by
  unfold eraseLocal
  induction h with
  | stop | call => rfl
  | loop _ ih => simp [erase, collapse, ih]
  | @act _ _ m dir p ls ty next f _ ih =>
    simp only [erase, node, collapse, ih 0]
    rw [collapse_menu _ _ ((fun i => erase (next i)) ∘ Fin.succ) (f ∘ Fin.succ) (fun i => ih i.succ)]
    rfl
  | @skip _ _ m ls ty next f out _ fold ih =>
    simp only [erase, node, collapse, ih 0]
    rw [collapse_menu _ _ ((fun i => erase (next i)) ∘ Fin.succ) (f ∘ Fin.succ) (fun i => ih i.succ)]
    exact combine_fold fold ls (fun i => (ty i).base)

theorem commutes {r : Fin n} {env known : Fin d → Bool} {g : Global n L k d}
    {x : Local n L k d} (h : Projects r env known g x) :
    ∃ out, eraseLocal x = some out ∧ project r env (erase g) = some out := by
  obtain ⟨out, reduced⟩ := reduces_of_good h.2
  exact ⟨out, reduced.correct, by rw [project, mark_erase r env known g, h.1]; exact reduced.correct⟩


/-- A role absent from a loop need not project the body at all. In
    particular, no merge premise about the body's branches is needed. -/
theorem project_absent_loop {r : Fin n} {env : Fin d → Bool} {body : G n L (d+1)}
    (dead : live r (push false env) body = false) :
    project r env (.mu body) = some .end := by
  simp [project, mark, dead, collapse]

theorem project_live_loop {r : Fin n} {env : Fin d → Bool} {body : G n L (d+1)}
    (active : live r (push false env) body = true) :
    project r env (.mu body) = Option.map Term.mu (project r (push true env) body) := by
  simp [project, mark, active, collapse]

end Basic

end Mpst.Refinement.Recursive
