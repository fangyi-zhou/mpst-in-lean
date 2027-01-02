import Mpst.Connection.Correspondence.Simulation

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

def line {α : Type} : List α → Scoped.Term Unit α Empty 0
  | [] => .end
  | a :: w => .branch () a [] (line w) .nil

theorem route_line (w : List (Interaction n L)) : Route (line w) w := by
  induction w with
  | nil => exact .stop
  | cons _ _ ih => exact .choose .here ih

theorem line_prefix {w v : List (Interaction n L)} (path : Route (line w) v) :
    v.IsPrefix w := by
  induction w generalizing v with
  | nil => rw [line] at path; cases path; simp
  | cons a w ih =>
    rw [line] at path
    cases path with
    | stop => simp
    | choose sel tail =>
      cases sel with
      | here => simpa using ih tail
      | there h => cases h

theorem local_line {w v : List (Port n L)} :
    (∃ t, Run LocalStep v (line w) t) ↔ v.IsPrefix w := by
  induction v generalizing w with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨_, .empty⟩⟩
  | cons p v ih =>
    cases w with
    | nil =>
      simp only [line, List.prefix_nil, reduceCtorEq, iff_false]
      rintro ⟨_, run⟩; cases run; rename_i step _; cases step
    | cons a w =>
      simp only [line, List.cons_prefix_cons]
      constructor
      · rintro ⟨_, run⟩
        cases run; rename_i step tail
        cases step; rename_i sel
        cases sel with
        | here => exact ⟨rfl, ih.mp ⟨_, tail⟩⟩
        | there h => cases h
      · rintro ⟨rfl, h⟩
        obtain ⟨_, run⟩ := ih.mpr h
        exact ⟨_, .cons (.choose .here) run⟩

theorem agreement_views (w : List (Interaction n L)) (d : Fin n → List (Port n L)) :
    (∃ v, Route (line w) v ∧ ∀ r, (d r).IsPrefix (view r v)) ↔
      ∀ r, ∃ t, Run LocalStep (d r) ((fun r => line (view r w)) r) t := by
  constructor
  · rintro ⟨v, path, ok⟩ r
    obtain ⟨tail, rfl⟩ := line_prefix path
    exact local_line.mpr ((ok r).trans ⟨view r tail, by simp [view]⟩)
  · exact fun h => ⟨w, route_line w, fun r => local_line.mp (h r)⟩

theorem agreement (w : List (Interaction n L)) :
    Compatible (line w) tr ↔ Accepted (fun r => line (view r w)) tr :=
  agreement_views w (fun r => observed r tr)

theorem line_project (r : Fin n) (w : List (Interaction n L)) (flags : Fin 0 → Bool) :
    projectAt r flags (line w) = some (line (view r w)) := by
  induction w generalizing flags with
  | nil => rfl
  | cons a w ih =>
    simp [line, projectAt, BinderPolicy.projectAt, BinderPolicy.projectRest, ih]
    change ((match a.port r with
      | none => some (line (view r w))
      | some p => some (Scoped.Term.branch () p [] (line (view r w)) .nil)).bind (fun x => some x)) =
        some (line (view r (a :: w)))
    cases h : a.port r <;> simp [view, h, line]

theorem line_guarded {α : Type} (w : List α) : (line w).guarded := by
  induction w with
  | nil => rfl
  | cons a w ih => exact Bool.and_eq_true_iff.mpr ⟨ih, rfl⟩

theorem line_enabled (w : List (Interaction n L)) : enabled (fun _ => true) (line w) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

variable [DecidableEq L]

theorem line_distinct (w : List (Port n L)) : (line w).distinctLabels := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [line, Scoped.Term.distinctLabels, Scoped.Branches.labels,
      Scoped.Branches.distinctAlternatives, ih]

theorem compiled_line (w : List (Interaction n L)) :
    compile (line w) = some (endpoints fun r => line (view r w)) := by
  refine compile_iff.mpr ⟨line_guarded _, line_enabled _, fun r => ?_⟩
  simp [project, BinderPolicy.project, line_guarded, line_enabled, line_project, line_distinct]

theorem linear_correspondence (w : List (Interaction n L)) (bound : Capacity) :
    Forward (line w) (fun r => line (view r w)) bound ∧
    Backward (line w) (fun r => line (view r w)) bound :=
  (correspondence_iff (compiled_line w)).mpr fun {_ _} _ => agreement w

end Mpst.Connection.Choreography
