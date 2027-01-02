import Mpst.Connection.Core.Linear

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

variable {α : Type} {d : Nat}

def chain (xs : List α) (t : Scoped.Term Unit α Empty d) :=
  xs.foldr (fun a u => Scoped.Term.branch () a [] u .nil) t

def body (xs : List α) : Scoped.Term Unit α Empty 1 := chain xs (.var 0)
def loop (xs : List α) : Scoped.Term Unit α Empty 0 := .mu (body xs)

def rounds (xs : List α) : Nat → List α
  | 0 => []
  | i+1 => xs ++ rounds xs i

theorem expand (xs : List α) : (body xs).unfold = chain xs (loop xs) := by
  suffices ∀ (ys : List α), (body ys).substitute (fun _ => loop xs) = chain ys (loop xs) by
    unfold Scoped.Term.unfold
    have eq : (fun i : Fin 1 => Fin.cases (loop xs) Scoped.Term.var i) = fun _ => loop xs := by
      funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
    unfold loop at eq
    rw [eq]
    exact this xs
  intro ys
  induction ys with
  | nil => rfl
  | cons a ys ih => exact congrArg (fun t => Scoped.Term.branch () a [] t .nil) ih

theorem rounds_mono (xs : List α) {i j : Nat} (le : i ≤ j) :
    (rounds xs i).IsPrefix (rounds xs j) := by
  induction i generalizing j with
  | zero => simp [rounds]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨t, eq⟩ := ih (j := j) (by omega)
      exact ⟨t, by simp [rounds, ← eq]⟩

theorem route_chain (xs : List (Interaction n L)) {v} (path : Route g v) :
    Route (chain xs g) (xs ++ v) := by
  induction xs with
  | nil => exact path
  | cons a xs ih => exact .choose .here ih

theorem route_rounds (xs : List (Interaction n L)) (i : Nat) :
    Route (loop xs) (rounds xs i) := by
  induction i with
  | zero => exact .stop
  | succ i ih => apply Route.unfold; rw [expand]; exact route_chain xs ih

theorem route_bound {v : List (Interaction n L)} (path : Route g v)
    (xs ys : List (Interaction n L)) (eq : g = chain ys (loop xs)) :
    ∃ i, v.IsPrefix (ys ++ rounds xs i) := by
  induction path generalizing ys with
  | stop => exact ⟨0, by simp⟩
  | unfold _ ih =>
    cases ys with
    | cons => contradiction
    | nil =>
      change Scoped.Term.mu _ = Scoped.Term.mu (body xs) at eq
      cases eq
      obtain ⟨i, p⟩ := ih xs (expand xs)
      exact ⟨i+1, p⟩
  | choose sel _ ih =>
    cases ys with
    | nil => contradiction
    | cons a ys =>
      change Scoped.Term.branch _ _ _ _ _ = Scoped.Term.branch () a [] (chain ys (loop xs)) .nil at eq
      cases eq
      cases sel with
      | there h => cases h
      | here =>
        obtain ⟨i, p⟩ := ih ys rfl
        exact ⟨i, by simpa using p⟩

def cycleAt (xs : List α) : Scoped.Term Unit α Empty 0 :=
  if xs.isEmpty then .end else loop xs

theorem run_chain (xs : List (Port n L)) (u : Local n L 0) :
    Run LocalStep xs (chain xs u) u := by
  induction xs with
  | nil => exact .empty
  | cons a xs ih => exact .cons (.choose .here) ih

theorem run_rounds (xs : List (Port n L)) (i : Nat) :
    Run LocalStep (rounds xs i) (cycleAt xs) (cycleAt xs) := by
  induction i with
  | zero => exact .empty
  | succ i ih =>
    apply Run.append _ ih
    cases xs with
    | nil => exact .empty
    | cons a xs =>
      apply Run.cons (middle := chain xs (cycleAt (a :: xs))) _ (run_chain _ _)
      apply LocalStep.unfold
      rw [expand]
      exact .choose .here

theorem run_bound {v : List (Port n L)} {u t : Local n L 0}
    (run : Run LocalStep v u t) (xs ys : List (Port n L)) (eq : u = chain ys (cycleAt xs)) :
    ∃ i, v.IsPrefix (ys ++ rounds xs i) := by
  induction run generalizing ys with
  | empty => exact ⟨0, by simp⟩
  | cons step _ ih =>
    subst_vars
    cases ys with
    | cons a ys =>
      change LocalStep _ (.branch () a [] (chain ys (cycleAt xs)) .nil) _ at step
      cases step; rename_i sel
      cases sel with
      | there h => cases h
      | here =>
        obtain ⟨i, p⟩ := ih ys rfl
        exact ⟨i, by simpa using p⟩
    | nil =>
      cases xs with
      | nil => change LocalStep _ .end _ at step; cases step
      | cons a xs =>
        change LocalStep _ (.mu (body (a :: xs))) _ at step
        cases step; rename_i head
        rw [expand] at head
        change LocalStep _ (.branch () a [] (chain xs (cycleAt (a :: xs))) .nil) _ at head
        cases head; rename_i sel
        cases sel with
        | there h => cases h
        | here =>
          obtain ⟨i, p⟩ := ih xs rfl
          exact ⟨i+1, by simpa [rounds] using p⟩

theorem common_bound (f : Fin n → Nat) : ∃ m, ∀ r, f r ≤ m := by
  suffices ∀ rs : List (Fin n), ∃ m, ∀ r ∈ rs, f r ≤ m by
    obtain ⟨m, ok⟩ := this (List.finRange n)
    exact ⟨m, fun r => ok r (List.mem_finRange r)⟩
  intro rs
  induction rs with
  | nil => exact ⟨0, by simp⟩
  | cons a rs ih =>
    obtain ⟨m, ok⟩ := ih
    refine ⟨max (f a) m, ?_⟩
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ok r mem) (Nat.le_max_right _ _)

theorem view_rounds (r : Fin n) (xs : List (Interaction n L)) (i : Nat) :
    view r (rounds xs i) = rounds (view r xs) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp_all [rounds, view]

def periodic (ys xs : List (Interaction n L)) := chain ys (loop xs)
def periodicLocals (ys xs : List (Interaction n L)) (r : Fin n) :=
  chain (view r ys) (cycleAt (view r xs))

theorem periodic_agreement_views (ys xs : List (Interaction n L)) (d : Fin n → List (Port n L)) :
    (∃ v, Route (periodic ys xs) v ∧ ∀ r, (d r).IsPrefix (view r v)) ↔
      ∀ r, ∃ t, Run LocalStep (d r) ((periodicLocals ys xs) r) t := by
  constructor
  · rintro ⟨v, path, fits⟩ r
    obtain ⟨i, tail, eq⟩ := route_bound path xs ys rfl
    have p : (d r).IsPrefix (view r ys ++ rounds (view r xs) i) := by
      apply (fits r).trans
      exact ⟨view r tail, by rw [← view_rounds]; simpa [view] using congrArg (view r) eq⟩
    obtain ⟨suffix, eq'⟩ := p
    have run := (run_chain (view r ys) _).append (run_rounds (view r xs) i)
    rw [← eq'] at run
    obtain ⟨_, prefixRun, _⟩ := Run.split_append _ run
    exact ⟨_, prefixRun⟩
  · intro accepted
    have each (r : Fin n) := run_bound (accepted r).choose_spec (view r xs) (view r ys) rfl
    obtain ⟨m, bound⟩ := common_bound fun r => (each r).choose
    refine ⟨_, route_chain ys (route_rounds xs m), fun r => ?_⟩
    have eq : view r (ys ++ rounds xs m) = view r ys ++ rounds (view r xs) m := by
      rw [← view_rounds]; simp [view]
    rw [eq]
    apply (each r).choose_spec.trans
    obtain ⟨tail, e⟩ := rounds_mono (view r xs) (bound r)
    exact ⟨tail, by simp [← e]⟩

theorem periodic_agreement (ys xs : List (Interaction n L)) :
    Compatible (periodic ys xs) tr ↔ Accepted (periodicLocals ys xs) tr :=
  periodic_agreement_views ys xs (fun r => observed r tr)

end Mpst.Connection.Choreography
