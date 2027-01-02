import Mpst.Connection.Core.Choices
import Mpst.Connection.Correspondence.Demand

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} [DecidableEq L]

open Choices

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
