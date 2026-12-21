import Mpst.Connection.Correspondence

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

def requests (r : Fin n) : Port n L → Option L
  | .request peer l => if peer = r then some l else none
  | _ => none

def accepts (s : Fin n) : Port n L → Option L
  | .accept peer l => if peer = s then some l else none
  | _ => none

theorem handshake_labels (s r : Fin n) (es : List (Event n L)) :
    (observed s es).filterMap (requests r) = (observed r es).filterMap (accepts s) := by
  simp only [observed, List.filterMap_filterMap]
  congr 1
  funext e
  match e with
  | .connect c l =>
    have ne := c.distinct
    simp [Event.port]; (repeat' split) <;> simp [requests, accepts] <;> grind
  | .disconnect c => simp [Event.port]; (repeat' split) <;> rfl
  | .data ⟨.send, _, _⟩ | .data ⟨.receive, _, _⟩ =>
    simp [Event.port]; (repeat' split) <;> rfl

variable [DecidableEq L]

/-- A finite unary prefix suffices to rule out a particular first request.
    Reject unknown menus and recursion before the distinguishing action. -/
def excludes (r : Fin n) (bad : L) : {d : Nat} → Local n L d → Bool
  | _, .end => true
  | _, .branch _ p _ t .nil =>
    match requests r p with
    | none => excludes r bad t
    | some l => decide (l ≠ bad)
  | _, _ => false

theorem excludes_sound {r : Fin n} {bad : L} {u v : Local n L 0} {ps}
    (ok : excludes r bad u) (run : Run LocalStep ps u v) :
    (ps.filterMap (requests r)).head? ≠ some bad := by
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
    other arm ends, or its first accept distinguishes it from this arm. -/
def informed (s : Fin n) (x y : Family n L) (r : Fin n) : Bool :=
  decide (r = s) || decide (x r = y r) || match y r with
    | .end => true
    | .branch _ (.accept peer l) _ _ .nil => decide (peer = s) && excludes r l (x s)
    | _ => false

def Reads (t : Local n L 0) (r : Fin n) (es : List (Event n L)) :=
  ∃ u, Run LocalStep (observed r es) t u

theorem informed_sound {s r : Fin n} {x y : Family n L} (ok : informed s x y r)
    (actor : Reads (x s) s tr) (other : Reads (y r) r tr) : Reads (x r) r tr := by
  simp only [informed, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (rfl | eq) | cond
  · exact actor
  · rw [eq]; exact other
  obtain ⟨v, run⟩ := other
  unfold Reads
  generalize h : observed r tr = ps at run ⊢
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
          simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
          obtain ⟨rfl, avoid⟩ := cond
          exact (excludes_sound avoid actor.choose_spec (by rw [handshake_labels, h]; simp [accepts])).elim

end Mpst.Connection.Choreography
