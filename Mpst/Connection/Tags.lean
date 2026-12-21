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
    | some l => decide (l.2 ≠ bad)
  | _, _ => false

theorem excludes_sound {r : Fin n} {bad : L} {u v : Local n L 0} {ps}
    (ok : excludes r bad u) (run : Run LocalStep ps u v) :
    (ps.filterMap (outputs r)).head?.map Prod.snd ≠ some bad := by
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

def expose {α : Type} : Scoped.Term Unit α Empty 0 → Scoped.Term Unit α Empty 0
  | .mu t => t.unfold
  | t => t

/-- For every other participant, either the two controls coincide, the
    other arm ends, or its first input distinguishes it from this arm. -/
def direct (s : Fin n) (x y : Family n L) (r : Fin n) : Bool :=
  decide (r = s) || decide (expose (x r) = expose (y r)) || match y r with
    | .end => true
    | .branch _ (.accept peer l) _ _ .nil | .branch _ (.recv peer l) _ _ .nil => decide (peer = s) && excludes r l (x s)
    | _ => false

def Reads (t : Local n L 0) (r : Fin n) (es : Demand n L) :=
  ∃ u, Run LocalStep (es r) t u

omit [DecidableEq L] in
theorem read_expose {t : Local n L 0} {d r} : Reads (expose t) r d ↔ Reads t r d := by
  cases t with
  | mu u =>
    unfold Reads
    generalize d r = ps
    constructor
    · rintro ⟨_, p⟩
      cases p with
      | empty => exact ⟨_, .empty⟩
      | cons h tail => exact ⟨_, .cons (.unfold h) tail⟩
    · rintro ⟨_, p⟩
      cases p with
      | empty => exact ⟨_, .empty⟩
      | cons h tail => cases h; exact ⟨_, .cons (by assumption) tail⟩
  | _ => rfl

theorem direct_sound {s r : Fin n} {x y : Family n L} (ok : direct s x y r)
    (co : Consistent d) (actor : Reads (x s) s d) (other : Reads (y r) r d) : Reads (x r) r d := by
  by_cases ne : s = r
  · subst r; exact actor
  simp only [direct, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (rfl | eq) | cond
  · exact actor
  · apply read_expose.mp
    rw [eq]
    exact read_expose.mpr other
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

/-- Follow the other arm's first input back towards the deciding role.
    A simple path needs at most n hops. Cycles cannot certify themselves. -/
def via (s : Fin n) (x y : Family n L) : Nat → Fin n → Bool
  | 0, r => direct s x y r
  | fuel+1, r => direct s x y r || match y r with
    | .branch _ p _ _ .nil => p.inputPeer.any fun q => direct q x y r && via s x y fuel q
    | _ => false

def informed (s : Fin n) (x y : Family n L) := via s x y n

theorem via_sound {s : Fin n} {x y : Family n L} (co : Consistent d)
    (reads : ∀ r, Reads (x r) r d ∨ Reads (y r) r d) (actor : Reads (x s) s d)
    {fuel r} (ok : via s x y fuel r) : Reads (x r) r d := by
  induction fuel generalizing r with
  | zero => exact (reads r).elim id (direct_sound ok co actor)
  | succ fuel ih =>
    rw [via, Bool.or_eq_true] at ok
    rcases ok with directOK | forwarded
    · exact (reads r).elim id (direct_sound directOK co actor)
    split at forwarded <;> try contradiction
    simp only [Option.any] at forwarded
    split at forwarded <;> try contradiction
    obtain ⟨edge, path⟩ := Bool.and_eq_true_iff.mp forwarded
    exact (reads r).elim id (direct_sound edge co (ih path))

end Mpst.Connection.Choreography
