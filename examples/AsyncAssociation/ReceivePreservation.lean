import Mpst.Scoped.AsyncAssociationReceivePreservation

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Async (State Phase Event FifoEvent fifoChannel)
open Scoped.Async.Association
open Scoped.Local (Head)
open Scoped.Local.Async (Tree AsyncSubSubsort)

private abbrev Runtime := State (Fin 2) String Unit 0
private abbrev Endpoint := Tree (Fin 2) String Unit
private abbrev Context := TypingContext 2 String Unit Endpoint

private def channel : Scoped.Channel (Fin 2) := ⟨0, 1, by decide⟩
private def fifo := fifoChannel channel
private def action : Event (Fin 2) String Unit := receiveEvent fifo "Go" []
private def localEvent : FifoEvent 2 String Unit := action.toCfsm

private def pending : Runtime := .branch (.pending channel 0) "Go" [] .end .nil
private def ended : Endpoint := Tree.graft .end
private def receiveHead : Head (Fin 2) String Unit Endpoint :=
  .choice .receive 0 ⟨"Go", [], ended⟩ []
private def listening : Endpoint := Tree.graft receiveHead

private def before : Context :=
  fun role => if role = 0 then some ([(1, ("Go", []))], ended) else some ([], listening)
private def after : Context := fun _ => some ([], ended)

private theorem exact_subtype (endpoint : Endpoint) :
    AsyncSubSubsort Eq Tree.observes Tree.observes endpoint endpoint := by
  have same : Local.SyncSub Tree.observes Tree.observes endpoint endpoint :=
    Local.SyncSub.refl (invariant := fun _ => True)
      (fun state _ => ⟨state.head, rfl, fun _ _ => trivial⟩) trivial
  exact AsyncSubSubsort.of_existing Eq (fun _ => rfl)
    (same.async Tree.observes_functional Tree.observes_functional)

private theorem before_associated : AssociatedContext Eq Tree.observes Tree.observes pending before := by
  have roles : ∀ role : Fin 2, role = 0 ∨ role = 1 := by decide
  constructor
  · intro role _
    rcases roles role with rfl | rfl
    · refine ⟨(_, ended), [(1, ("Go", []))], ended, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) _,
        exact_subtype ended⟩
      exact Projects.of_head (fun _ => Tree.head_graft _) (fun off => nomatch off) .branch
        (.pendingSender rfl .refl (.terminated (Tree.head_graft _)))
    · refine ⟨([], listening), [], listening, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) _,
        exact_subtype listening⟩
      exact Projects.of_head (fun off => nomatch off) (fun _ => rfl) .branch
        (.pendingReceiver rfl (Tree.head_graft _) (.terminated (Tree.head_graft _)))
  · intro role absent
    rcases roles role with rfl | rfl <;> cases absent

private theorem local_receive : ContextStep Eq Tree.observes localEvent before after := by
  refine ⟨⟨listening, ended, rfl, rfl, ⟨receiveHead, Tree.head_graft _, .choose List.mem_cons_self⟩⟩, ?_, ?_⟩
  · intro role other
    have sender : role = 0 := by
      have roles : role = 0 ∨ role = 1 := (show ∀ role : Fin 2, role = 0 ∨ role = 1 by decide) role
      exact roles.resolve_right (fun same => other (same.trans (show localEvent.subject = 1 from rfl).symm))
    subst role
    rfl
  · refine ⟨[], ⟨rfl, .nil⟩, ?_⟩
    intro role
    have roles : role = 0 ∨ role = 1 := (show ∀ role : Fin 2, role = 0 ∨ role = 1 by decide) role
    rcases roles with rfl | rfl <;> exact .refl

private def fifoBefore : Cfsm.Queues 2 (String × List Unit) :=
  fun peer => if peer = fifo then [("Go", [])] else []

private theorem projectedFifos : Scoped.Async.QueueProjection pending fifoBefore := by
  intro peer
  have projection : Scoped.Async.ChannelProjection peer pending
      (Scoped.Async.prependMessage peer fifo ("Go", []) []) := .pending .here .end
  simpa only [fifoBefore, Scoped.Async.prependMessage] using projection

/-- The final receive discharges the projected queue and leaves both roles
idle at the terminal global state. -/
example : ∃ matched, SubsortedStep Eq matched pending .end ∧
    EventSubtype Eq localEvent matched.toCfsm ∧ AssociatedContext Eq Tree.observes Tree.observes .end after := by
  let valid (type : Endpoint) : Prop := type = ended ∨ type = listening
  have progress (type : Endpoint) (holds : valid type) :
      ∃ head, Tree.observes type head ∧ (head.alternatives.map Local.Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next := by
    rcases holds with rfl | rfl
    · exact ⟨.end, Tree.head_graft _, by simp [Head.alternatives], by simp [Head.alternatives]⟩
    · refine ⟨receiveHead, Tree.head_graft _, by simp [receiveHead, Head.alternatives], ?_⟩
      intro alt offered
      change alt ∈ [⟨"Go", [], ended⟩] at offered
      obtain rfl := List.mem_singleton.mp offered
      exact .inl rfl
  have initial {role : Fin 2} {endpoint : Endpoint}
      (found : before.endpoint role = some endpoint) : valid endpoint := by
    by_cases sender : role = 0
    · have same : ended = endpoint := by simpa [before, TypingContext.endpoint, sender] using found
      exact .inl same.symm
    · have same : listening = endpoint := by simpa [before, TypingContext.endpoint, sender] using found
      exact .inr same.symm
  obtain ⟨matched, residual, step, compared, associated⟩ :=
    AssociatedContext.receive_complete Tree.observes_functional progress initial
      before_associated local_receive rfl projectedFifos (by decide)
  have sameChannel : Global.channel matched.communication = channel :=
    Scoped.Async.fifoChannel_eq_iff.mp compared.2.1.symm
  have consumed := (pending_receive_eq compared.1.symm sameChannel step).2.2
  exact ⟨matched, consumed ▸ step, compared, consumed ▸ associated⟩

end Mpst.Examples.AsyncAssociation
