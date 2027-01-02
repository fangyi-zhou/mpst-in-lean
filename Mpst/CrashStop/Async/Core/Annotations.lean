import Mpst.CrashStop.Async.Liveness.RoleOccurrence

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {L S : Type} {p : Fin n} {f f' : Failed n} {R : Fin n → Prop}
  {g h : Runtime n L S 0} {e : Action n L S}

/-- Definition 4.1. The failure map supplies dagger annotations on
    occurrences. Neither set includes a role after its last occurrence. -/
def LiveRole (f : Failed n) (g : Runtime n L S 0) (p : Fin n) :=
  OccursIn p g ∧ f p = false

def CrashedRole (f : Failed n) (g : Runtime n L S 0) (p : Fin n) :=
  OccursIn p g ∧ f p = true

theorem Reduces.failure_status (step : Reduces R f e g h) (p : Fin n) :
    after f e p = true ↔ f p = true ∨ e = .crash p := by
  cases e <;> simp [after,mark,replaceAt] <;> grind

/-- Lemma 4.14, including the provenance of a newly annotated role. -/
theorem Reduces.no_revival (step : Reduces R f e g h) (p : Fin n) :
    (CrashedRole (after f e) h p → e ≠ .crash p → CrashedRole f g p) ∧
    (LiveRole (after f e) h p → LiveRole f g p) ∧
    (CrashedRole (after f e) h p → e = .crash p → LiveRole f g p) := by
  refine ⟨fun a ne => ⟨step.occurs a.1,((step.failure_status p).mp a.2).resolve_right ne⟩,?_,?_⟩
  · intro a
    refine ⟨step.occurs a.1,Bool.eq_false_iff.mpr fun dead => ?_⟩
    exact Bool.noConfusion (a.2.symm.trans ((step.failure_status p).mpr (.inl dead)))
  · intro a eq
    refine ⟨step.occurs a.1,?_⟩
    subst e
    exact (failure_iff.mp step).2.1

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
    (path : Run (transition R) trace (f,g) (f',h)) : WellAnnotated R f' h :=
  transition.invariant (WellAnnotated R) (fun h step => WellAnnotated.step h step) path ok

/-- The failure map remembers a crash even when the last occurrence
    of a role has disappeared from the global type. -/
theorem recorded_crashes {trace} (path : Run (transition R) trace (f,g) (f',h)) (p : Fin n) :
    f' p = true ↔ f p = true ∨ .crash p ∈ trace := by
  suffices ∀ {s t : Failed n × Runtime n L S 0} {es}, Run (transition R) es s t →
      (t.1 p = true ↔ s.1 p = true ∨ .crash p ∈ es) from this path
  intro s t es run
  induction run with
  | empty => simp
  | cons step _ ih =>
    rw [ih, step.2, step.1.failure_status, List.mem_cons, or_assoc]
    simp only [eq_comm (a := Action.crash p)]

theorem reachable_annotations {trace} {source : Global n L S 0}
    (path : Run (transition R) trace (fun _ => false,Scoped.Async.initial source) (f,h)) :
    WellAnnotated R f h :=
  (annotated (fun _ dead => by cases dead.2)).run path

end Mpst.CrashStop.Async.Protocol.Committed
