import Mpst.CrashStop.Async.Participants

namespace Mpst.CrashStop.Async.Protocol.Committed
open Scoped.Async.Association (hasParticipant)

variable {n : Nat} {L S : Type} {p : Fin n} {f f' : Failed n} {R : Fin n → Prop}
  {g h : Runtime n L S 0} {e : Action n L S}

/-- Definition 4.1. The failure map supplies dagger annotations on
    occurrences. Neither set includes a role after its last occurrence. -/
def LiveRole (f : Failed n) (g : Runtime n L S 0) (p : Fin n) :=
  hasParticipant p g ∧ f p = false

def CrashedRole (f : Failed n) (g : Runtime n L S 0) (p : Fin n) :=
  hasParticipant p g ∧ f p = true

theorem Reduces.failure_status (step : Reduces R f e g h) (p : Fin n) :
    after f e p = true ↔ f p = true ∨ e = .crash p := by
  cases e <;> simp [after,mark,replaceAt] <;> grind

/-- Lemma 4.14, including the provenance of a newly annotated role. -/
theorem Reduces.no_revival (step : Reduces R f e g h) (p : Fin n) :
    (CrashedRole (after f e) h p → e ≠ .crash p → CrashedRole f g p) ∧
    (LiveRole (after f e) h p → LiveRole f g p) ∧
    (CrashedRole (after f e) h p → e = .crash p → LiveRole f g p) := by
  refine ⟨fun a ne => ⟨step.participant a.1,((step.failure_status p).mp a.2).resolve_right ne⟩,?_,?_⟩
  · intro a
    refine ⟨step.participant a.1,Bool.eq_false_iff.mpr fun dead => ?_⟩
    exact Bool.noConfusion (a.2.symm.trans ((step.failure_status p).mpr (.inl dead)))
  · intro a eq
    refine ⟨step.participant a.1,?_⟩
    subst e
    cases step with
    | action ordinary => exact (ordinary _ rfl).elim
    | failure _ alive => exact alive

/-- Definition 4.15. Membership in the failure map and disjointness
    are representation invariants. Reliability is a semantic condition. -/
structure WellAnnotated (R : Fin n → Prop) (f : Failed n) (g : Runtime n L S 0) : Prop where
  unreliable : ∀ p, CrashedRole f g p → ¬ R p
  recorded : ∀ p, CrashedRole f g p → f p = true
  disjoint : ∀ p, LiveRole f g p → ¬ CrashedRole f g p

theorem annotated (ok : ∀ p, CrashedRole f g p → ¬ R p) : WellAnnotated R f g :=
  ⟨ok,fun _ a => a.2,fun _ a b => Bool.noConfusion (a.2.symm.trans b.2)⟩

/-- Lemma 4.16. No projectability assumption is needed. -/
theorem WellAnnotated.step (ok : WellAnnotated R f g) (step : Reduces R f e g h) :
    WellAnnotated R (after f e) h := by
  apply annotated
  intro p dead
  by_cases eq : e = .crash p
  · subst e
    exact (failure_iff.mp step).1
  exact ok.unreliable p ((step.no_revival p).1 dead eq)

theorem WellAnnotated.run {trace} (ok : WellAnnotated R f g)
    (path : Run (transition R) trace (f,g) (f',h)) : WellAnnotated R f' h := by
  induction trace generalizing f g with
  | nil => cases path; exact ok
  | cons e rest ih =>
    cases path with
    | @cons _ _ mid _ _ step suffix =>
      obtain ⟨j,u⟩ := mid
      obtain ⟨move,status⟩ := step
      apply ih _ suffix
      change j = after f e at status
      rw [status]
      exact ok.step move

/-- The failure map remembers a crash even when the last occurrence
    of a role has disappeared from the global type. -/
theorem recorded_crashes {trace} (path : Run (transition R) trace (f,g) (f',h)) (p : Fin n) :
    f' p = true ↔ f p = true ∨ .crash p ∈ trace := by
  induction trace generalizing f g with
  | nil => cases path; simp
  | cons e rest ih =>
    cases path with
    | @cons _ _ mid _ _ step suffix =>
      obtain ⟨j,u⟩ := mid
      obtain ⟨move,status⟩ := step
      change j = after f e at status
      change Reduces R f e g u at move
      rw [ih suffix,status,move.failure_status]
      rw [List.mem_cons, or_assoc, eq_comm (a := e)]

theorem reachable_annotations {trace} {source : Global n L S 0}
    (path : Run (transition R) trace (fun _ => false,Scoped.Async.initial source) (f,h)) :
    WellAnnotated R f h :=
  (annotated (fun _ dead => by cases dead.2)).run path

end Mpst.CrashStop.Async.Protocol.Committed
