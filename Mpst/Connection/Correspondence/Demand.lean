import Mpst.Connection.Core.Global

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type}

/-- Local observations remaining after a finite global prefix. -/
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

end Mpst.Connection.Choreography
