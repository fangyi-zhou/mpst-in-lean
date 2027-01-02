import Mpst.Scoped.Syntax.Local
import Mpst.Refinement.Recursive.Control

namespace Mpst.Refinement.Recursive
open Scoped

namespace Basic

variable {n k d m : Nat} {L : Type}

abbrev G (n : Nat) (L : Type) := Scoped.Global (Fin n) L Base
abbrev S (n : Nat) (L : Type) := Term (Silent.Guard (Fin n)) L Base
abbrev T (n : Nat) (L : Type) := Scoped.Local (Fin n) L Base
abbrev Alts (C L : Type) := Branches C L Base

mutual
  /-- Participation on Chapter 2 syntax, independent of any refinements.
      A loop's own back edge cannot establish participation. -/
  def live (r : Fin n) : {d : Nat} → (Fin d → Bool) → G n L d → Bool
    | _, _, .end => false
    | _, env, .var i => env i
    | _, env, .mu g => live r (push false env) g
    | _, env, .branch c _ _ g gs =>
      Loop.active r c || (live r env g || anyLive r env gs)

  def anyLive (r : Fin n) : {d : Nat} → (Fin d → Bool) →
      Alts (Channel (Fin n)) L d → Bool
    | _, _, .nil => false
    | _, env, .cons _ _ g gs => live r env g || anyLive r env gs
end

mutual
  /-- Stage one of basic projection. Postpone merging a bystander's
      alternatives until after the binder participation test. -/
  def mark (r : Fin n) : {d : Nat} → (Fin d → Bool) → G n L d → S n L d
    | _, _, .end => .end
    | _, env, .var i => if env i then .var i else .end
    | _, env, .mu g =>
      if live r (push false env) g then .mu (mark r (push true env) g) else .end
    | _, env, .branch c l s g gs =>
      if live r env (.branch c l s g gs) then
        .branch (Loop.guard r c) l s (mark r env g) (markAlts r env gs)
      else .end

  def markAlts (r : Fin n) : {d : Nat} → (Fin d → Bool) →
      Alts (Channel (Fin n)) L d → Alts (Silent.Guard (Fin n)) L d
    | _, _, .nil => .nil
    | _, env, .cons l s g gs => .cons l s (mark r env g) (markAlts r env gs)
end

variable (r : Fin n) (env : Fin d → Bool) (ls : Fin m → L)
  (sorts : Fin m → Base) (f : Fin m → G n L d)

private theorem any_menu : anyLive r env (menu ls sorts f) =
    decide (∃ i, live r env (f i) = true) := by
  induction m with
  | zero => simp [menu, anyLive]
  | succ m ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [menu, anyLive, ih, Bool.or_eq_true, decide_eq_true_eq, Function.comp_apply]
    rw [Fin.exists_fin_succ (n := m)]

private theorem mark_menu : markAlts r env (menu ls sorts f) =
    menu ls sorts (fun i => mark r env (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [menu, markAlts, ih, Function.comp_def]

theorem live_erase (g : Global n L k d) : live r env (erase g) = occurs r env g := by
  induction g with
  | stop | call => rfl
  | loop _ _ _ _ ih => exact ih _
  | @choice _ _ m _ _ _ _ ih =>
    simp only [erase, node, live, any_menu, Function.comp_apply, occurs, fun i => ih i env]
    apply congrArg (_ || ·)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [Fin.exists_fin_succ (n := m)]

theorem mark_erase (known : Fin d → Bool) (g : Global n L k d) :
    mark r env (erase g) = erase (candidate r env known g) := by
  induction g with
  | stop => rfl
  | call => simp only [candidate, erase, mark]; split <;> rfl
  | loop p _ _ _ ih =>
    simp only [candidate, erase, mark, live_erase]
    split
    · simp only [erase, ih _ (push (p r) known)]
    · rfl
  | choice c ls ty next ih =>
    have eq := live_erase r env (.choice c ls ty next)
    simp only [erase, node] at eq
    simp only [candidate, erase, node, mark, eq]
    split
    · simp only [erase, node, mark_menu, Function.comp_apply, fun i => ih i env known]
      <;> rfl
    · rfl

end Basic

end Mpst.Refinement.Recursive
