import Mpst.Connection.Choices
import Mpst.Connection.Global

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

open Choices

abbrev Demand (n : Nat) (L : Type) := Fin n → List (Port n L)

def rest (a : Interaction n L) (d : Demand n L) : Demand n L :=
  fun r => if (a.port r).isSome then (d r).tail else d r

def Fits (d : Demand n L) (w : List (Interaction n L)) :=
  ∀ r, (d r).IsPrefix (view r w)

def Realised (g : Global n L 0) (d : Demand n L) := ∃ w, Route g w ∧ Fits d w

def mass (d : Demand n L) := ((List.finRange n).map fun r => (d r).length).sum

theorem mass_drop (a : Interaction n L) (d : Demand n L) :
    mass (rest a d) ≤ mass d ∧
    ∀ r, (a.port r).isSome → d r ≠ [] → mass (rest a d) < mass d := by
  suffices ∀ rs : List (Fin n),
      let weight := fun (v : Demand n L) => (rs.map fun r => (v r).length).sum
      weight (rest a d) ≤ weight d ∧
        ∀ r ∈ rs, (a.port r).isSome → d r ≠ [] → weight (rest a d) < weight d by
    have h := this (List.finRange n)
    exact ⟨h.1, fun r => h.2 r (List.mem_finRange r)⟩
  intro rs
  induction rs with
  | nil => simp
  | cons i rs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at *
    obtain ⟨le, lt⟩ := ih
    have small : (rest a d i).length ≤ (d i).length := by
      unfold rest; split <;> simp
    refine ⟨Nat.add_le_add small le, ?_⟩
    intro r pos somePort active
    rcases pos with rfl | mem
    · have e : rest a d r = (d r).tail := by simp [rest, somePort]
      rw [e]
      have : (d r).length > 0 := List.length_pos_iff.mpr active
      simp only [List.length_tail] at this ⊢; omega
    · exact Nat.add_lt_add_of_le_of_lt small (lt r mem somePort active)

variable [DecidableEq L]

def agrees (a : Interaction n L) (d : Demand n L) : Bool :=
  (List.finRange n).all fun r => match a.port r, d r with
    | some p, q :: _ => decide (p = q)
    | _, _ => true

theorem fits_cons {a : Interaction n L} {d w} :
    Fits d (a :: w) ↔ agrees a d ∧ Fits (rest a d) w := by
  simp only [Fits, agrees, List.all_eq_true, List.mem_finRange, true_implies, ← forall_and]
  apply forall_congr'
  intro r
  cases h : a.port r <;> cases ht : d r <;> simp [view, rest, h, ht, eq_comm]

def empty (d : Demand n L) := (List.finRange n).all fun r => (d r).isEmpty

omit [DecidableEq L] in
theorem fits_nil {d : Demand n L} : Fits d [] ↔ empty d := by
  simp [Fits, view, empty]

/-- Two approximations. Fuel exhaustion defaults to false for witnesses
    and true for exclusions, so neither result relies on a depth bound. -/
def search (fallback : Bool) : Nat → Global n L 0 → Demand n L → Bool
  | 0, _, _ => fallback
  | fuel+1, t, d => empty d || match t with
    | .end => false
    | .var i => Fin.elim0 i
    | .mu b => search fallback fuel b.unfold d
    | .branch _ a args u us => (edges (.cons a args u us)).any fun p =>
        agrees p.1 d && search fallback fuel p.2 (rest p.1 d)

theorem witness {fuel d} (ok : search false fuel g d) :
    ∃ w, Route g w ∧ Fits d w := by
  induction fuel generalizing g d with
  | zero => contradiction
  | succ f ih =>
    rw [search.eq_def, Bool.or_eq_true] at ok
    rcases ok with h | h
    · exact ⟨[], .stop, fits_nil.mpr h⟩
    cases g with
    | «end» => contradiction
    | var i => exact Fin.elim0 i
    | mu b =>
      obtain ⟨w, path, fits⟩ := ih (g := b.unfold) (d := d) h
      exact ⟨w, .unfold path, fits⟩
    | branch guardVal a args u us =>
      cases guardVal
      obtain ⟨⟨b,v⟩, mem, good⟩ := List.any_eq_true.mp
        (show (edges (.cons a args u us)).any (fun p =>
          agrees p.1 d && search false f p.2 (rest p.1 d)) from h)
      obtain ⟨yes, next⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨w, path, fits⟩ := ih next
      exact ⟨_, .choose (mem_edges.mp mem) path, fits_cons.mpr ⟨yes, fits⟩⟩

theorem possible {w d} (path : Route g w) (fits : Fits d w) (fuel : Nat) :
    search true fuel g d := by
  induction fuel generalizing g d w with
  | zero => rfl
  | succ f ih =>
    rw [search.eq_def, Bool.or_eq_true]
    cases path with
    | stop => exact .inl (fits_nil.mp fits)
    | unfold path => exact .inr (ih path fits)
    | choose sel path =>
      obtain ⟨yes, more⟩ := fits_cons.mp fits
      exact .inr (List.any_eq_true.mpr ⟨_, mem_edges.mpr sel,
        Bool.and_eq_true_iff.mpr ⟨yes, ih path more⟩⟩)

end Mpst.Connection.Choreography
