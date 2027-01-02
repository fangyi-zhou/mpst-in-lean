import Mpst.Refinement.Finite.Scope

namespace Mpst.Refinement

variable {n : Nat} {L X : Type} [DecidableEq X] {u v : GlobalState n L X}

structure WellFormed (u : GlobalState n L X) : Prop extends Valid u where
  projects : ∀ r, Silent.Projectable r u.2

theorem WellFormed.step {a} (wf : WellFormed u) (move : GlobalStep a u v) : WellFormed v :=
  ⟨wf.toValid.step move, fun r => (wf.projects r).step move.control⟩

theorem WellFormed.run {trace} (wf : WellFormed u) (path : Run GlobalStep trace u v) :
    WellFormed v := by
  induction path with
  | empty => exact wf
  | cons st _ ih => exact ih (wf.step st)

theorem WellFormed.progress (wf : WellFormed u) (active : ¬ Scoped.Term.Exposes u.2 .end) :
    ∃ a v, GlobalStep a u v :=
  Refinement.progress wf.form wf.reserved active

theorem WellFormed.initial_network {G : GType n L X} (wf : WellFormed ([], G)) :
    ∃ m, (∀ r, Silent.Projects r G (m r)) ∧ Associated ([], G) (initial m) := by
  let m := fun r => Classical.choose (wf.projects r)
  have proj : ∀ r, Silent.Projects r G (m r) := fun r => Classical.choose_spec (wf.projects r)
  exact ⟨m, proj, associated_initial wf.form proj⟩

theorem WellFormed.correspondence {G : GType n L X} (wf : WellFormed ([], G)) :
    ∃ m B, (∀ r, Silent.Projects r G (m r)) ∧ Bisimulation B ∧ B ([], G) (initial m) := by
  obtain ⟨m, proj, assoc⟩ := wf.initial_network
  exact ⟨m, Associated, proj, bisimulation, assoc⟩

end Mpst.Refinement
