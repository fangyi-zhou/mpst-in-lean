import Mpst.Connection.Analysis.Periodic

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

variable {α : Type} {d : Nat}

theorem chain_project (r : Fin n) (ys : List (Interaction n L)) {t : Global n L d}
    {u : Local n L d} (base : ∀ flags, projectAt r flags t = some u) (flags : Fin d → Bool) :
    projectAt r flags (chain ys t) = some (chain (view r ys) u) := by
  induction ys generalizing flags with
  | nil => exact base flags
  | cons a ys ih =>
    change projectAt r flags (.branch () a [] (chain ys t) .nil) = _
    simp [projectAt, BinderPolicy.projectAt, BinderPolicy.projectRest, ih]
    change ((match a.port r with
      | none => some (chain (view r ys) u)
      | some p => some (Scoped.Term.branch () p [] (chain (view r ys) u) .nil)).bind
        (fun x => some x)) = some (chain (view r (a :: ys)) u)
    cases h : a.port r <;> simp [view, h, chain]

theorem loop_project (r : Fin n) (xs : List (Interaction n L)) (flags : Fin 0 → Bool) :
    projectAt r flags (loop xs) = some (cycleAt (view r xs)) := by
  have h := chain_project r xs (t := .var (0 : Fin 1)) (u := .var 0) (fun _ => rfl)
  simp only [loop, body, projectAt, BinderPolicy.projectAt, h]
  cases view r xs <;> rfl

theorem chain_guarded (ys : List α) {t : Scoped.Term Unit α Empty d} (ok : t.guarded) :
    (chain ys t).guarded := by
  induction ys with
  | nil => exact ok
  | cons a ys ih => exact Bool.and_eq_true_iff.mpr ⟨ih, rfl⟩

theorem loop_guarded (a : α) (xs : List α) : (loop (a :: xs)).guarded :=
  Bool.and_eq_true_iff.mpr ⟨chain_guarded xs (t := .var (0 : Fin 1)) rfl, rfl⟩

theorem chain_enabled (ys : List (Interaction n L)) {t : Global n L d}
    (ok : enabled (fun _ => true) t) : enabled (fun _ => true) (chain ys t) := by
  induction ys with
  | nil => exact ok
  | cons a ys ih => cases a <;> exact ih

theorem chain_distinct [DecidableEq α] (ys : List α) {t : Scoped.Term Unit α Empty d}
    (ok : t.distinctLabels) : (chain ys t).distinctLabels := by
  induction ys with
  | nil => exact ok
  | cons a ys ih =>
    change (Scoped.Term.branch () a [] (chain ys t) .nil).distinctLabels = true
    simp [Scoped.Term.distinctLabels, Scoped.Branches.labels,
      Scoped.Branches.distinctAlternatives, ih]

variable [DecidableEq L]

theorem compiled_periodic (ys : List (Interaction n L)) (a : Interaction n L)
    (xs : List (Interaction n L)) :
    compile (periodic ys (a :: xs)) = some (endpoints (periodicLocals ys (a :: xs))) := by
  have gd := chain_guarded ys (loop_guarded a xs)
  have en : enabled (fun _ => true) (periodic ys (a :: xs)) :=
    chain_enabled ys (chain_enabled (a :: xs) (t := .var (0 : Fin 1)) rfl)
  refine compile_iff.mpr ⟨gd, en, fun r => ?_⟩
  have proj := chain_project r ys (loop_project r (a :: xs))
  have valid (v : List (Port n L)) : (cycleAt v).guarded ∧ (cycleAt v).distinctLabels := by
    cases v with
    | nil => exact ⟨rfl, rfl⟩
    | cons p ps => exact ⟨loop_guarded p ps, chain_distinct (p :: ps) (t := .var (0 : Fin 1)) rfl⟩
  obtain ⟨guarded, distinct⟩ := valid (view r (a :: xs))
  unfold periodic at en ⊢
  simp [project, BinderPolicy.project, gd, en, proj, periodicLocals, chain_guarded _ guarded, chain_distinct _ distinct]

theorem periodic_correspondence (ys : List (Interaction n L)) (a : Interaction n L)
    (xs : List (Interaction n L)) (bound : Capacity) :
    Forward (periodic ys (a :: xs)) (periodicLocals ys (a :: xs)) bound ∧
    Backward (periodic ys (a :: xs)) (periodicLocals ys (a :: xs)) bound :=
  (correspondence_iff (compiled_periodic ys a xs)).mpr fun {_ _} _ => periodic_agreement ys _

end Mpst.Connection.Choreography
