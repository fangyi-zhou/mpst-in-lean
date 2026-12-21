import Mpst.Connection.Tags
import Mpst.Connection.Lasso

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

abbrev Term (α : Type) := Scoped.Term Unit α Empty 0

def single {α : Type} (a : α) (u : Term α) : Term α := .branch () a [] u .nil
def binary {α : Type} (a : α) (u : Term α) (b : α) (v : Term α) : Term α :=
  .branch () a [] u (.cons b [] v .nil)

def join? {α : Type} : Term α → Term α → Option (Term α)
  | .end, t | t, .end => some t
  | .branch _ a [] u .nil, .branch _ b [] v .nil => some (binary a u b v)
  | _, _ => none

theorem reads_end {r : Fin n} (u : Local n L 0) (h : Reads .end r tr) : Reads u r tr := by
  obtain ⟨_, run⟩ := h
  unfold Reads
  generalize observed r tr = ps at run ⊢
  cases run with
  | empty => exact ⟨_, .empty⟩
  | cons step _ => cases step

theorem read_single {ps : List (Port n L)} {a u} :
    (∃ t, Run LocalStep ps (.branch () a [] u .nil) t) ↔
      ps = [] ∨ ∃ tail t, ps = a :: tail ∧ Run LocalStep tail u t := by
  constructor
  · rintro ⟨_, run⟩
    cases run with
    | empty => exact .inl rfl
    | cons step rest =>
      cases step; rename_i sel
      cases sel with
      | here => exact .inr ⟨_, _, rfl, rest⟩
      | there h => cases h
  · rintro (rfl | ⟨_, _, rfl, rest⟩)
    · exact ⟨_, .empty⟩
    · exact ⟨_, .cons (.choose .here) rest⟩

theorem join_reads {r : Fin n} {u v t : Local n L 0} (eq : join? u v = some t) :
    Reads t r tr ↔ Reads u r tr ∨ Reads v r tr := by
  unfold join? at eq
  split at eq <;> cases eq
  · exact ⟨Or.inr, fun h => h.elim (reads_end _) id⟩
  · exact ⟨Or.inl, fun h => h.elim id (reads_end _)⟩
  · unfold Reads
    rw [read_single, read_single]
    generalize observed r tr = ps
    constructor
    · rintro ⟨_, run⟩
      cases run with
      | empty => exact .inl (.inl rfl)
      | cons step rest =>
        cases step; rename_i sel
        cases sel with
        | here => exact .inl (.inr ⟨_, _, rfl, rest⟩)
        | there sel =>
          cases sel with
          | here => exact .inr (.inr ⟨_, _, rfl, rest⟩)
          | there h => cases h
    · rintro ((rfl | ⟨_, _, rfl, rest⟩) | (rfl | ⟨_, _, rfl, rest⟩))
      · exact ⟨_, .empty⟩
      · exact ⟨_, .cons (.choose .here) rest⟩
      · exact ⟨_, .empty⟩
      · exact ⟨_, .cons (.choose (.there .here)) rest⟩

theorem fork_route {a b : Interaction n L} {u v w} :
    Route (binary a u b v) w ↔ Route (single a u) w ∨ Route (single b v) w := by
  constructor
  · intro path
    cases path with
    | stop => exact .inl .stop
    | choose sel tail =>
      cases sel with
      | here => exact .inl (.choose .here tail)
      | there sel =>
        cases sel with
        | here => exact .inr (.choose .here tail)
        | there h => cases h
  · rintro (path | path) <;> cases path with
    | stop => exact .stop
    | choose sel tail =>
      cases sel with
      | here => first | exact .choose .here tail | exact .choose (.there .here) tail
      | there h => cases h

def Exact (src : Global n L 0) (loc : Family n L) :=
  ∀ es, Compatible src es ↔ Accepted loc es

variable [DecidableEq L]

theorem choose_arm {s : Fin n} {x y : Family n L} (ok : ∀ r, informed s x y r)
    (reads : ∀ r, Reads (x r) r tr ∨ Reads (y r) r tr) (actor : Reads (x s) s tr) :
    Accepted x tr := fun r => (reads r).elim id (informed_sound (ok r) actor)

theorem fork_exact {a b : Interaction n L} {u v} {x y z : Family n L} {s : Fin n}
    (left : Exact (single a u) x) (right : Exact (single b v) y)
    (joined : ∀ r, join? (x r) (y r) = some (z r))
    (tags : ∀ r, informed s x y r ∧ informed s y x r) : Exact (binary a u b v) z := by
  intro es
  constructor
  · rintro ⟨w, path, ok⟩ r
    apply (join_reads (r := r) (tr := es) (joined r)).mpr
    rcases fork_route.mp path with p | p
    · exact .inl ((left es).mp ⟨w, p, ok⟩ r)
    · exact .inr ((right es).mp ⟨w, p, ok⟩ r)
  · intro accepted
    have reads (r) := (join_reads (r := r) (tr := es) (joined r)).mp (accepted r)
    rcases reads s with l | h
    · obtain ⟨w, path, ok⟩ := (left es).mpr (choose_arm (fun r => (tags r).1) reads l)
      exact ⟨w, fork_route.mpr (.inl path), ok⟩
    · obtain ⟨w, path, ok⟩ := (right es).mpr (choose_arm (fun r => (tags r).2)
        (fun r => (reads r).symm) h)
      exact ⟨w, fork_route.mpr (.inr path), ok⟩

theorem Exact.correspondence (exactness : Exact g ls) (compiled : compile g = some (endpoints ls))
    (bound : Capacity) : Forward g ls bound ∧ Backward g ls bound :=
  (correspondence_iff compiled).mpr fun {_ _} _ => exactness _

/-- A syntax-directed sufficient fragment. Membership has no trace,
    queue, reachability or semantic inclusion premises. -/
inductive Fragment : Global n L 0 → Family n L → Prop where
  | finite (w : List (Interaction n L)) : Fragment (line w) (fun r => line (view r w))
  | repeating (ys : List (Interaction n L)) (a : Interaction n L) (xs : List (Interaction n L)) :
      Fragment (periodic ys (a :: xs)) (periodicLocals ys (a :: xs))
  | fork {a b : Interaction n L} {u v} {x y z : Family n L} (s : Fin n) :
      Fragment (single a u) x → Fragment (single b v) y →
      (∀ r, join? (x r) (y r) = some (z r)) →
      (∀ r, informed s x y r ∧ informed s y x r) →
      Fragment (binary a u b v) z

theorem Fragment.exactness (h : Fragment g ls) : Exact g ls := by
  induction h with
  | finite w => exact fun _ => agreement w
  | repeating ys a xs => exact fun _ => periodic_agreement ys (a :: xs)
  | fork _ _ _ joined tags left right => exact fork_exact left right joined tags

theorem Fragment.correspondence (h : Fragment g ls) (compiled : compile g = some (endpoints ls))
    (bound : Capacity) : Forward g ls bound ∧ Backward g ls bound :=
  h.exactness.correspondence compiled bound

end Mpst.Connection.Choreography
