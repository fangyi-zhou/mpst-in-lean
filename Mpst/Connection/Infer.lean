import Mpst.Connection.Cyclic

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

variable [DecidableEq L]

/-- Candidates are untrusted. Each proposed state and every split of a
    menu must pass the structural checks before the result can be used. -/
def guess (src : Global n L 0) : Family n L :=
  fun r => (projectAt r (fun _ => false) src).getD .end

omit [DecidableEq L] in
theorem guess_supported (src : Global n L 0) : Supported src (guess src) := by
  intro r
  by_cases hit : Visits r src
  · exact .inr hit
  left
  unfold guess
  cases eq : projectAt r (fun _ => false) src with
  | none => rfl
  | some t => exact absent_project hit eq

def advance (a : Interaction n L) (x : Family n L) : Family n L :=
  fun r => match a.port r, x r with
    | some _, .branch _ _ _ next .nil => next
    | _, t => t

def AtCut (cuts : List (Global n L 0)) : Cut n L :=
  fun src x => src ∈ cuts ∧ x = guess src

def backEdge (cuts : List (Global n L 0)) (seen : Bool)
    (src : Global n L 0) (x : Family n L) :=
  decide (src ∈ cuts) && seen &&
    decide (∀ r, expose (x r) = expose (guess src r))

/-- Fuel limits derivation search, never the runs covered by a certificate. -/
def walk (cuts : List (Global n L 0)) :
    Nat → Bool → Global n L 0 → Family n L → Bool
  | 0, seen, src, x => backEdge cuts seen src x
  | f+1, seen, src, x => backEdge cuts seen src x || match src with
    | .end => decide (∀ r, x r = .end)
    | .var i => Fin.elim0 i
    | .mu b => walk cuts f seen b.unfold (fun r => expose (x r))
    | .branch _ a _ t .nil =>
      let y := advance a x
      decide (∀ r, x r = prepend a y r) && walk cuts f true t y
    | .branch _ a _ t (.cons b _ u .nil) =>
      let l := guess (single a t)
      let r := guess (single b u)
      let s := a.link.sender
      (a.port s).isSome && (b.port s).isSome &&
        decide (∀ i, join? (l i) (r i) = some (x i)) &&
        decide (∀ i, informed s l r i ∧ informed s r l i) &&
        walk cuts f seen (single a t) l && walk cuts f seen (single b u) r
    | .branch _ _ _ _ (.cons _ _ _ (.cons ..)) => false

variable {cuts : List (Global n L 0)} {seen : Bool}

theorem backEdge_sound (ok : backEdge cuts seen g ls) : Layer (AtCut cuts) seen g ls := by
  simp only [backEdge, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact .align ok.2 (.returnTo ok.1.2 (guess_supported g) ⟨ok.1.1, rfl⟩)

private theorem noSorts (args : List Empty) : args = [] := by
  cases args with
  | nil => rfl
  | cons x => exact nomatch x

theorem walk_sound {fuel} (ok : walk cuts fuel seen g ls) : Layer (AtCut cuts) seen g ls := by
  induction fuel generalizing seen g ls with
  | zero => exact backEdge_sound ok
  | succ f ih =>
    rw [walk.eq_def, Bool.or_eq_true] at ok
    rcases ok with done | next
    · exact backEdge_sound done
    cases g with
    | «end» =>
      have eq : ls = fun _ => .end := funext (of_decide_eq_true next)
      subst ls
      exact .done (.finite [])
    | var i => exact Fin.elim0 i
    | mu b => exact .openHead (ih next)
    | branch guardVal a args t bs =>
      cases guardVal
      rw [noSorts args] at *
      cases bs with
      | nil =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at next
        exact (funext next.1 : ls = prepend a (advance a ls)) ▸
          (show Layer (AtCut cuts) seen (single a t) (prepend a (advance a ls)) from
            .prefix a (ih next.2))
      | cons b args u rest =>
        rw [noSorts args] at *
        cases rest with
        | cons => contradiction
        | nil =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at next
          exact .fork a.link.sender (ih next.1.2) (ih next.2) next.1.1.1.2 next.1.1.2
            next.1.1.1.1.1 next.1.1.1.1.2

/-- Collect the first binder on each branch. Nested calls are checked
    while walking the enclosing binder, with explicit cuts also supported. -/
def roots : {d : Nat} → Global n L d → List (Global n L d)
  | _, .mu b => [.mu b]
  | _, .branch _ _ _ t .nil => roots t
  | _, .branch _ _ _ t (.cons _ _ u .nil) => roots t ++ roots u
  | _, _ => []

def verify (cuts : List (Global n L 0)) (fuel : Nat) :=
  cuts.all fun src => walk cuts fuel false src (guess src)

theorem verify_sound {fuel} (ok : verify cuts fuel) : Closed (AtCut cuts) := by
  rintro src x ⟨mem, rfl⟩
  exact walk_sound (List.all_eq_true.mp ok src mem)

theorem guess_eq (compiled : compile g = some (endpoints ls)) : guess g = ls := by
  funext r
  have h := (compile_iff.mp compiled).2.2 r
  unfold project BinderPolicy.project at h
  split at h
  · contradiction
  obtain ⟨u, eq, check⟩ := Option.bind_eq_some_iff.mp h
  split at check <;> cases check
  simp [guess, projectAt, eq]

def certifies (src : Global n L 0) (fuel : Nat) := verify (src :: roots src) fuel

theorem certifies_sound {fuel} (compiled : compile g = some (endpoints ls))
    (ok : certifies g fuel) (bound : Capacity) :
    Forward g ls bound ∧ Backward g ls bound :=
  (verify_sound ok).correspondence ⟨List.mem_cons_self, (guess_eq compiled).symm⟩ compiled bound

/-- A checked compilation returns the actual endpoints and both simulations.
    Failure is inconclusive, including when the derivation search ran out of fuel. -/
def certifiedCompile (src : Global n L 0) (fuel : Nat) :
    Option {x : Family n L // compile src = some (endpoints x) ∧
      ∀ bound, Forward src x bound ∧ Backward src x bound} :=
  if h : src.guarded ∧ enabled (fun _ => true) src ∧
      ∀ r, project src r = some (guess src r) then
    if ok : certifies src fuel then
      some ⟨guess src, compile_iff.mpr h, certifies_sound (compile_iff.mpr h) ok⟩
    else none
  else none

end Mpst.Connection.Choreography
