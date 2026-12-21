import Mpst.Connection.History

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

variable [DecidableEq L] {d : Demand n L}

/-- A finite unary prefix suffices to rule out a particular first output.
    Reject unknown menus and recursion before the distinguishing action. -/
def excludes (r : Fin n) (bad : L) : {d : Nat} → Local n L d → Bool
  | _, .end => true
  | _, .branch _ p _ t .nil =>
    match outputs r p with
    | none => excludes r bad t
    | some l => decide (l ≠ bad)
  | _, _ => false

theorem excludes_sound {r : Fin n} {bad : L} {u v : Local n L 0} {ps}
    (ok : excludes r bad u) (run : Run LocalStep ps u v) :
    (ps.filterMap (outputs r)).head? ≠ some bad := by
  induction run with
  | empty => simp
  | cons step _ ih =>
    cases step with
    | unfold => simp [excludes] at ok
    | @choose _ _ _ _ bs sel =>
      cases bs with
      | cons => simp [excludes] at ok
      | nil =>
        cases sel with
        | there h => cases h
        | here =>
          rw [excludes] at ok
          split at ok <;> rename_i h
          · simpa [h] using ih ok
          · simpa [h] using of_decide_eq_true ok

abbrev Family (n : Nat) (L : Type) := Fin n → Local n L 0

/-- For every other participant, either the two controls coincide, the
    other arm ends, or its first input distinguishes it from this arm. -/
def informed (s : Fin n) (x y : Family n L) (r : Fin n) : Bool :=
  decide (r = s) || decide (x r = y r) || match y r with
    | .end => true
    | .branch _ (.accept peer l) _ _ .nil | .branch _ (.recv peer l) _ _ .nil => decide (peer = s) && excludes r l (x s)
    | _ => false

def Reads (t : Local n L 0) (r : Fin n) (es : Demand n L) :=
  ∃ u, Run LocalStep (es r) t u

theorem informed_sound {s r : Fin n} {x y : Family n L} (ok : informed s x y r)
    (co : Consistent d) (actor : Reads (x s) s d) (other : Reads (y r) r d) : Reads (x r) r d := by
  by_cases ne : s = r
  · subst r; exact actor
  simp only [informed, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (rfl | eq) | cond
  · exact actor
  · rw [eq]; exact other
  obtain ⟨v, run⟩ := other
  unfold Reads
  generalize h : d r = ps at run ⊢
  cases run with
  | empty => exact ⟨_, .empty⟩
  | @cons event _ _ _ _ step _ =>
    generalize he : y r = t at step cond
    cases step with
    | unfold => contradiction
    | @choose _ a _ _ bs sel =>
      cases bs with
      | cons => cases a <;> contradiction
      | nil =>
        cases sel with
        | there h => cases h
        | here =>
          cases event <;> try contradiction
          all_goals
            simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
            obtain ⟨rfl, avoid⟩ := cond
            obtain ⟨tail, eq⟩ := co ⟨_, _, ne⟩
            apply False.elim
            apply excludes_sound avoid actor.choose_spec
            rw [← eq]
            simp [h, inputs]

end Mpst.Connection.Choreography
