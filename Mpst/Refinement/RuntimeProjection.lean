import Mpst.Refinement.RuntimePreservation
import Mpst.Refinement.Preservation

namespace Mpst.Refinement.Recursive

variable {n k m : Nat} {L : Type} {r : Fin n} {s t : State n L} {e : Event n L}

/-- Projectability of the scoped continuation under all pending prefixes. -/
def State.cursorProjects (r : Fin n) : State n L → Prop
  | .cursor _ g => ∃ x, Projects r Fin.elim0 Fin.elim0 g x
  | .hold _ rest => rest.cursorProjects r

private theorem selected {Γ : World n (Fin k)} {c} {ls : Fin (m+1) → L} {ty}
    {next : Fin (m+1) → Global n L (k+1) 0}
    (h : (State.cursor Γ (.choice c ls ty next)).cursorProjects r) (i : Fin (m+1)) :
    (after Γ c (ty i) (next i)).cursorProjects r := by
  obtain ⟨_, rfl, good⟩ := h
  simp only [candidate] at good
  split at good
  · cases good with
    | choice _ _ all => exact ⟨_, rfl, all i⟩
  · rename_i no
    simp [occurs] at no
    exact ⟨_, candidate_absent _ (no.2 i), .stop⟩

private theorem opened {Γ : World n (Fin k)} {p ty a} {body : Global n L (k+1) 1}
    (h : (State.cursor Γ (.loop p ty a body)).cursorProjects r) :
    (State.cursor (bindData Γ p ty) (unfold p ty body)).cursorProjects r := by
  obtain ⟨_, rfl, good⟩ := h
  simp only [candidate] at good
  split at good
  · rename_i live
    cases good with
    | loop inner => exact ⟨_, candidate_unfold p ty body live, inner.unfolded _ _⟩
  · rename_i no
    exact ⟨_, absent_unfold p ty body (by simpa using no), .stop⟩

theorem Step.cursorProjects (st : Step e s t) (h : s.cursorProjects r) :
    t.cursorProjects r := by
  induction st with
  | select i => exact selected h i
  | pass _ _ ih => exact ih (selected h 0)
  | resume => exact h
  | cross _ _ ih => exact ih h
  | loop _ ih => exact ih (opened h)

end Mpst.Refinement.Recursive
