import Mpst.Scribble.SurfaceAsyncTranslation

namespace Mpst.Scribble.Surface.Async

open Scoped
open Scoped.Async (At StepAll StepAt)

variable {ρ : Type} {s t : Runtime ρ} {g h : Target ρ} {p : Channel ρ}
  {xs ys us vs : MenuOf ρ} {i : Nat} {l : String} {ps : List String} {e : Event ρ}

def width (xs : MenuOf ρ) : Nat :=
  match xs with
  | .nil => 0
  | .cons _ _ _ rest => width rest + 1

theorem at_left (found : At l ps g i xs) (ys : MenuOf ρ) : At l ps g i (cat xs ys) := by
  induction found with
  | here => rw [cat]; exact .here
  | there _ ih => rw [cat]; exact .there ih

theorem at_right (xs : MenuOf ρ) (found : At l ps g i ys) : At l ps g (i + width xs) (cat xs ys) := by
  cases xs with
  | nil => simpa [cat, width] using found
  | cons _ _ _ rest =>
    rw [cat, width, ← Nat.add_assoc]
    exact .there (at_right rest found)

theorem at_split {xs : MenuOf ρ} {i : Nat} (found : At l ps g i (cat xs ys)) :
    At l ps g i xs ∨ ∃ j, i = j + width xs ∧ At l ps g j ys := by
  cases xs with
  | nil => exact .inr ⟨i, by simp [width], by simpa [cat] using found⟩
  | cons _ _ _ rest =>
    rw [cat] at found
    cases found with
    | here => exact .inl .here
    | there tail =>
      rcases at_split (xs := rest) tail with left | ⟨j, rfl, right⟩
      · exact .inl (.there left)
      · exact .inr ⟨j, by simp [width, Nat.add_assoc], right⟩
termination_by xs

theorem all_cat {xs us : MenuOf ρ} (left : StepAll e xs us) (right : StepAll e ys vs) :
    StepAll e (cat xs ys) (cat us vs) := by
  cases xs with
  | nil => cases left; simpa [cat] using right
  | cons _ _ _ rest =>
    cases left with
    | cons head tail => rw [cat, cat]; exact .cons head (all_cat (xs := rest) tail right)
termination_by xs

/-- Carry the induction hypothesis on every continuation through a menu split. -/
inductive Across (P : Target ρ → Target ρ → Prop) : MenuOf ρ → MenuOf ρ → Prop where
  | nil : Across P .nil .nil
  | cons {g h : Target ρ} {xs ys : MenuOf ρ} {l ps} : P g h → Across P xs ys →
      Across P (.cons l ps g xs) (.cons l ps h ys)

theorem Across.split {xs us : MenuOf ρ} {P : Target ρ → Target ρ → Prop} (all : Across P (cat xs ys) us) :
    ∃ left right, us = cat left right ∧ Across P xs left ∧ Across P ys right := by
  cases xs with
  | nil => exact ⟨.nil, us, by simp [cat], .nil, by simpa [cat] using all⟩
  | cons l ps g rest =>
    rw [cat] at all
    cases all with
    | cons head tail =>
      obtain ⟨_, _, rfl, left, right⟩ := Across.split (xs := rest) tail
      exact ⟨.cons l ps _ _, _, by rw [cat], .cons head left, right⟩
termination_by xs

theorem advance_at (found : At l ps g i xs) (move : Scoped.Async.Step e g h) :
    ∃ ys, StepAt e i xs ys ∧ At l ps h i ys := by
  induction found with
  | here => exact ⟨_, .here move, .here⟩
  | there _ ih =>
    obtain ⟨_, moved, selected⟩ := ih
    exact ⟨_, .there moved, .there selected⟩

/-- Reflect the step of the selected continuation at the same position. -/
def AtMove (P : Target ρ → Target ρ → Prop) (i : Nat) (xs ys : MenuOf ρ) : Prop :=
  ∀ {l ps g}, At l ps g i xs → ∃ h, P g h ∧ At l ps h i ys

theorem at_unique {k qs} (a : At l ps g i xs) (b : At k qs h i xs) :
    l = k ∧ ps = qs ∧ g = h := by
  induction a with
  | here => cases b; exact ⟨rfl, rfl, rfl⟩
  | there _ ih => cases b with | there tail => exact ih tail

end Mpst.Scribble.Surface.Async
