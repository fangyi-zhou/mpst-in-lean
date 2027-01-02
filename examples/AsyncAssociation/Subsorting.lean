import Mpst.Scoped.Async.Association.Variance.LocalSubtyping
import Mpst.Scoped.Async.Association.Context.Syntax

namespace Mpst.Examples.AsyncAssociation

open Scoped.Local.Async

private abbrev Act := Action (Fin 2) String Nat

private def sendNarrow : Act := ⟨.send, 0, "Result", [0]⟩
private def sendWide : Act := ⟨.send, 0, "Result", [1]⟩
private def receiveNarrow : Act := ⟨.receive, 1, "Request", [0]⟩
private def receiveWide : Act := ⟨.receive, 1, "Request", [1]⟩

private theorem covariant : sendNarrow.Subsort (· ≤ ·) sendWide :=
  ⟨rfl, rfl, rfl, .cons (by decide) .nil⟩

private theorem contravariant : receiveWide.Subsort (· ≤ ·) receiveNarrow :=
  ⟨rfl, rfl, rfl, .cons (by decide) .nil⟩

/-- An early output may narrow its payload while the delayed input widens its payload. -/
example : RefinesSubsort (· ≤ ·)
    (.cons sendNarrow (.cons receiveWide .end))
    (.cons receiveNarrow (.cons sendWide .end)) := by
  have continues : RefinesSubsort (· ≤ ·) (.cons receiveWide .end) (.cons receiveNarrow .end) :=
    .cons _ contravariant (.of_step _ .end)
  refine .of_step _ (.matchAction sendNarrow sendWide [receiveNarrow] _ _ covariant ?_ ?_ continues)
  · intro skipped member
    obtain rfl := List.mem_singleton.mp member
    exact .inl rfl
  · intro _
    exact continues.sameActions _

open Scoped.Async.Association

private abbrev Endpoint := Scoped.Local (Fin 2) String Nat 0
private abbrev Context := TypingContext 2 String Nat Endpoint

private def receiverType : Endpoint :=
  .branch (.receive, 0) "Request" [1] .end .nil

private def queuedRequest : Context :=
  Fin.cases (some ([(1, ("Request", [0]))], .end)) (fun _ => some ([], receiverType))

private def drained : Context :=
  fun _ => some ([], .end)

private def receiveRequest : Scoped.Async.FifoEvent 2 String Nat :=
  ⟨.receive, ⟨0, 1, by decide⟩, ("Request", [1])⟩

/-- The event has the endpoint's accepted payload, and the queue loses
the actual narrower payload at its head. -/
example : ContextStep (· ≤ ·) Scoped.Local.observes receiveRequest queuedRequest drained := by
  refine ⟨⟨receiverType, .end, rfl, rfl, Scoped.Local.observes_step_iff.mpr .selectHead⟩, ?_, ?_⟩
  · decide
  · refine ⟨[0], ⟨rfl, .cons (by decide) .nil⟩, ?_⟩
    intro sender
    refine Fin.cases ?_ (fun other => ?_) sender
    · exact .refl
    · exact .refl

end Mpst.Examples.AsyncAssociation
