import Mpst.Connection.Tags
import Mpst.Connection.Periodic

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : Demand n L}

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
  generalize tr r = ps at run ⊢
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
    generalize tr r = ps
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

def Matches (src : Global n L 0) (loc : Family n L) (d : Demand n L) :=
  (∃ w, Route src w ∧ Fits d w) ↔ ∀ r, Reads (loc r) r d

def Exact (src : Global n L 0) (loc : Family n L) :=
  ∀ d, Consistent d → Matches src loc d

variable [DecidableEq L]

theorem choose_arm {s : Fin n} {x y : Family n L} (co : Consistent tr) (ok : ∀ r, informed s x y r)
    (reads : ∀ r, Reads (x r) r tr ∨ Reads (y r) r tr) (actor : Reads (x s) s tr) :
    ∀ r, Reads (x r) r tr := fun r => (reads r).elim id (informed_sound (ok r) co actor)

theorem fork_matches {a b : Interaction n L} {u v} {x y z : Family n L} {s : Fin n}
    {es} (co : Consistent es) (left : Matches (single a u) x es) (right : Matches (single b v) y es)
    (joined : ∀ r, join? (x r) (y r) = some (z r))
    (tags : ∀ r, informed s x y r ∧ informed s y x r) : Matches (binary a u b v) z es := by
  constructor
  · rintro ⟨w, path, ok⟩ r
    apply (join_reads (r := r) (tr := es) (joined r)).mpr
    rcases fork_route.mp path with p | p
    · exact .inl (left.mp ⟨w, p, ok⟩ r)
    · exact .inr (right.mp ⟨w, p, ok⟩ r)
  · intro accepted
    have reads (r) := (join_reads (r := r) (tr := es) (joined r)).mp (accepted r)
    rcases reads s with l | h
    · obtain ⟨w, path, ok⟩ := left.mpr (choose_arm co (fun r => (tags r).1) reads l)
      exact ⟨w, fork_route.mpr (.inl path), ok⟩
    · obtain ⟨w, path, ok⟩ := right.mpr (choose_arm co (fun r => (tags r).2)
        (fun r => (reads r).symm) h)
      exact ⟨w, fork_route.mpr (.inr path), ok⟩

theorem Exact.correspondence (exactness : Exact g ls) (compiled : compile g = some (endpoints ls))
    (bound : Capacity) : Forward g ls bound ∧ Backward g ls bound :=
  (correspondence_iff compiled).mpr fun {_ _} wire => exactness _ (consistent wire)

def prepend (a : Interaction n L) (x : Family n L) (r : Fin n) :=
  match a.port r with
  | none => x r
  | some p => single p (x r)

omit [DecidableEq L] in
theorem blank {d : Demand n L} (h : Fits d []) (x : Family n L) : ∀ r, Reads (x r) r d := by
  intro r
  have nil : d r = [] := by simpa [view] using h r
  unfold Reads
  rw [nil]
  exact ⟨_, .empty⟩

theorem prepend_reads {a : Interaction n L} {d} {x : Family n L} :
    (∀ r, Reads (prepend a x r) r d) ↔ agrees a d ∧ ∀ r, Reads (x r) r (rest a d) := by
  simp only [agrees, List.all_eq_true, List.mem_finRange, true_implies, ← forall_and]
  apply forall_congr'
  intro r
  unfold Reads prepend rest
  cases h : a.port r with
  | none => simp
  | some p =>
    simp only [single, read_single]
    cases d r with
    | nil => simp; exact ⟨_, .empty⟩
    | cons l tail => simp [eq_comm, and_assoc]

theorem prefix_matches {a : Interaction n L} {d}
    (ok : agrees a d → Matches g ls (rest a d)) :
    Matches (single a g) (prepend a ls) d := by
  constructor
  · rintro ⟨w, path, fits⟩
    cases path with
    | stop => exact blank fits _
    | choose sel path =>
      cases sel with
      | there h => cases h
      | here =>
        obtain ⟨good, more⟩ := fits_cons.mp fits
        exact prepend_reads.mpr ⟨good, (ok good).mp ⟨_, path, more⟩⟩
  · intro reads
    obtain ⟨good, more⟩ := prepend_reads.mp reads
    obtain ⟨_, path, fits⟩ := (ok good).mpr more
    exact ⟨_, .choose .here path, fits_cons.mpr ⟨good, fits⟩⟩

/-- A syntax-directed sufficient fragment. Membership has no trace,
    queue, reachability or semantic inclusion premises. -/
inductive Fragment : Global n L 0 → Family n L → Prop where
  | finite (w : List (Interaction n L)) : Fragment (line w) (fun r => line (view r w))
  | repeating (ys : List (Interaction n L)) (a : Interaction n L) (xs : List (Interaction n L)) :
      Fragment (periodic ys (a :: xs)) (periodicLocals ys (a :: xs))
  | prefix (a : Interaction n L) {src x} : Fragment src x → Fragment (single a src) (prepend a x)
  | fork {a b : Interaction n L} {u v} {x y z : Family n L} (s : Fin n) :
      Fragment (single a u) x → Fragment (single b v) y →
      (∀ r, join? (x r) (y r) = some (z r)) →
      (∀ r, informed s x y r ∧ informed s y x r) →
      Fragment (binary a u b v) z

theorem Fragment.exactness (h : Fragment g ls) : Exact g ls := by
  induction h with
  | finite w => exact fun d _ => agreement_views w d
  | repeating ys a xs => exact fun d _ => periodic_agreement_views ys (a :: xs) d
  | «prefix» _ _ ih => exact fun _ co => prefix_matches fun ok => ih _ (co.rest ok)
  | fork _ _ _ joined tags left right =>
    exact fun _ co => fork_matches co (left _ co) (right _ co) joined tags

theorem Fragment.correspondence (h : Fragment g ls) (compiled : compile g = some (endpoints ls))
    (bound : Capacity) : Forward g ls bound ∧ Backward g ls bound :=
  h.exactness.correspondence compiled bound

end Mpst.Connection.Choreography
