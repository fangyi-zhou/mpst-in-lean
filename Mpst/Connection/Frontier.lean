import Mpst.Connection.Projection

namespace Mpst.Connection.Check

variable {n : Nat} {L : Type}

abbrev Ty (n : Nat) (L : Type) := Local n L 0
abbrev Edge (n : Nat) (L : Type) := Port n L × Ty n L

def edges : Scoped.Branches Unit (Port n L) Empty 0 → List (Edge n L)
  | .nil => []
  | .cons p _ u us => (p,u) :: edges us

def front : Nat → Ty n L → Option (List (Edge n L))
  | _, .end => some []
  | _, .branch _ p _ u us => some ((p,u) :: edges us)
  | _, .var i => Fin.elim0 i
  | 0, .mu _ => none
  | k+1, .mu b => front k b.unfold

theorem mem_edges {us : Scoped.Branches Unit (Port n L) Empty 0} {p u} :
    (p,u) ∈ edges us ↔ Scoped.Branches.Selects p [] u us := by
  induction us using edges.induct with
  | case1 => simp [edges]; intro h; cases h
  | case2 a args v vs ih =>
    have empty : args = [] := by cases args with | nil => rfl | cons e => exact nomatch e
    subst args
    simp only [edges, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | pos)
      · exact .here
      · exact .there pos
    · intro sel
      cases sel with
      | here => exact .inl ⟨rfl, rfl⟩
      | there h => exact .inr h

theorem front_iff {t : Ty n L} {k xs} (ok : front k t = some xs) {p u} :
    (p,u) ∈ xs ↔ LocalStep p t u := by
  induction k, t using front.induct with
  | case1 => rw [front] at ok; cases ok; simp; intro h; cases h
  | case2 _ guard a args v vs =>
    cases guard
    rw [front] at ok
    cases ok
    rw [show (a,v) :: edges vs = edges (.cons a args v vs) from by rw [edges], mem_edges]
    exact ⟨.choose, by intro move; cases move; assumption⟩
  | case3 _ i => exact Fin.elim0 i
  | case4 => cases ok
  | case5 _ _ ih =>
    rw [ih ok]
    exact ⟨.unfold, by intro move; cases move; assumption⟩

variable [DecidableEq L]

def menu (t : Ty n L) := (front 8 t).getD []

def Checked (t : Ty n L) : Prop :=
  (front 8 t).isSome ∧ ((menu t).map Prod.fst).Nodup

instance (t : Ty n L) : Decidable (Checked t) := by unfold Checked; infer_instance

omit [DecidableEq L] in
theorem Checked.mem {t : Ty n L} (ok : Checked t) {p u} :
    (p,u) ∈ menu t ↔ LocalStep p t u := by
  have found := ok.1
  unfold menu
  cases h : front 8 t with
  | none => rw [h] at found; contradiction
  | some => exact front_iff h

private theorem lookup_iff {xs : List (Edge n L)} {p u}
    (nd : (xs.map Prod.fst).Nodup) : xs.lookup p = some u ↔ (p,u) ∈ xs := by
  induction xs with
  | nil => simp
  | cons pair xs ih =>
    rcases pair with ⟨a,b⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases eq : p = a
    · subst p
      have off : (a,u) ∉ xs := fun h => nd.1 (List.mem_map_of_mem h)
      simp [List.lookup, off, eq_comm]
    · have miss : (p == a) = false := by simp [eq]
      simp [List.lookup, eq, miss, ih nd.2]

def nextCtrl (e : Event n L) (r : Fin n) (t : Ty n L) :=
  match e.port r with
  | none => some t
  | some p => (menu t).lookup p

theorem Checked.control {t : Ty n L} (ok : Checked t) {e r u} {ls : Fin n → Ty n L} :
    nextCtrl e r t = some u ↔ ControlRule (endpoints ls) e r t u := by
  cases h : e.port r with
  | none => simp [nextCtrl, ControlRule, h, eq_comm]
  | some p => simp only [nextCtrl, ControlRule, h]; exact (lookup_iff ok.2).trans ok.mem

end Mpst.Connection.Check
