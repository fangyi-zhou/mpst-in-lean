import Mpst.Scoped.Async.Association.Definition

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Async (State Configuration FifoEvent)
open Scoped.Async.Association

private abbrev Runtime := State (Fin 2) String Unit 0
private abbrev Context := TypingContext 2 String Unit (Scoped.Async.Endpoint 2 String Unit)

private def stray : FifoEvent 2 String Unit :=
  ⟨.send, ⟨0, 1, by decide⟩, ("Stray", [])⟩

private def before : Configuration 2 String Unit :=
  Configuration.initial (Fin.cases (.branch (.send, 1) "Stray" [] .end .nil) (fun _ => .end))

private def after : Configuration 2 String Unit :=
  ⟨fun _ => .end, fun channel => if channel = stray.channel then [stray.message] else []⟩

private theorem stray_send : ContextStep Eq Local.observes stray
    (TypingContext.ofConfiguration before) (TypingContext.ofConfiguration after) := by
  apply contextStep_ofConfiguration_iff.mpr
  refine ⟨.selectHead, by decide, ?_, ?_⟩
  · simp [before, after, Configuration.initial, Cfsm.emptyQueues, stray]
  · intro channel different
    simp [before, after, Configuration.initial, Cfsm.emptyQueues, different]

private theorem end_wellFormed : RuntimeWellFormed (.end : Runtime) := by
  refine ⟨rfl, rfl, ?_, fun _ => ⟨0, rfl⟩⟩
  intro trace after run
  cases run with
  | empty => intro role present; cases present
  | cons moved _ => cases moved

/-- Definition 21 leaves entries outside the global role set unrestricted.
Such an entry can send even when the global type has terminated. -/
theorem printed_completeness_counterexample :
    ∃ (global : Runtime) (context next : Context) (event : FifoEvent 2 String Unit),
      RuntimeWellFormed global ∧ Associated Eq Local.observes Local.observes global context ∧
      ContextStep Eq Local.observes event context next ∧
      ¬ (∃ globalEvent residual, Step globalEvent global residual) := by
  refine ⟨.end, _, _, stray, end_wellFormed, associated_end _ _ _ _, stray_send, ?_⟩
  rintro ⟨_, _, moved⟩
  cases moved

end Mpst.Examples.AsyncAssociation
