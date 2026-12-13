import Mpst.Scoped.AsyncAssociationCompleteness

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

private def message : Communication (Fin 2) String Unit := ⟨0, 1, by decide, "Go", []⟩
private def ready : Runtime := .branch (.ready channel) "Go" [] .end .nil
private def sendHead : Head (Fin 2) String Unit Endpoint :=
  .choice .send 1 ⟨"Go", [], ended⟩ []
private def sending : Endpoint := Tree.graft sendHead
private def start : Context :=
  fun role => if role = 0 then some ([], sending) else some ([], listening)

private theorem start_associated : AssociatedContext Eq Tree.observes Tree.observes ready start := by
  have roles : ∀ role : Fin 2, role = 0 ∨ role = 1 := by decide
  constructor
  · intro role _
    rcases roles role with rfl | rfl
    · refine ⟨([], sending), [], sending, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) [],
        exact_subtype sending⟩
      exact .of_head (fun off => nomatch off) (fun _ => rfl) .branch
        (.readyActive (.readySend rfl) (Tree.head_graft _) (.refl _) (.cons (.terminated (Tree.head_graft _)) .nil))
    · refine ⟨([], listening), [], listening, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) [],
        exact_subtype listening⟩
      exact .of_head (fun off => nomatch off) (fun _ => rfl) .branch
        (.readyActive (.readyReceive rfl) (Tree.head_graft _) (.refl _) (.cons (.terminated (Tree.head_graft _)) .nil))
  · intro role absent
    rcases roles role with rfl | rfl <;> cases absent

private theorem local_send : ContextStep Eq Tree.observes (Event.mk .send message).toCfsm start before := by
  refine ⟨⟨sending, ended, rfl, rfl, ⟨sendHead, Tree.head_graft _, .choose List.mem_cons_self⟩⟩, ?_, ?_⟩
  · intro role other
    have away : role ≠ 0 := other
    simp [TypingContext.endpoint, start, before, away]
  · refine ⟨[], rfl, ?_⟩
    intro role
    have roles : role = 0 ∨ role = 1 := (show ∀ role : Fin 2, role = 0 ∨ role = 1 by decide) role
    rcases roles with rfl | rfl <;> exact .refl

private def validEndpoint (type : Endpoint) : Prop :=
  type = ended ∨ type = listening ∨ type = sending

private theorem validEndpoint_progress (type : Endpoint) (holds : validEndpoint type) :
    ∃ head, Tree.observes type head ∧ (head.alternatives.map Local.Alternative.label).Nodup ∧
      ∀ alt ∈ head.alternatives, validEndpoint alt.next := by
  rcases holds with rfl | rfl | rfl
  · exact ⟨.end, Tree.head_graft _, by simp [Head.alternatives], by simp [Head.alternatives]⟩
  · refine ⟨receiveHead, Tree.head_graft _, by simp [receiveHead, Head.alternatives], ?_⟩
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact .inl rfl
  · refine ⟨sendHead, Tree.head_graft _, by simp [sendHead, Head.alternatives], ?_⟩
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact .inl rfl

/-- The head send commits the branch, enqueues its payload, and establishes
the associated pending state used by the final receive below. -/
theorem head_send_preserves_association :
    SubsortedStep Eq ⟨.send, message⟩ ready pending ∧
      AssociatedContext Eq Tree.observes Tree.observes pending before := by
  have finite : FiniteRuntime ready := .ready .end .nil
  have emptyFifos : Scoped.Async.QueueProjection ready (fun _ => []) :=
    fun peer => .ready (fun _ => rfl) .end .nil
  have initial {role : Fin 2} {endpoint : Endpoint}
      (found : start.endpoint role = some endpoint) : validEndpoint endpoint := by
    by_cases sender : role = 0
    · have same : sending = endpoint := by simpa [start, TypingContext.endpoint, sender] using found
      exact .inr (.inr same.symm)
    · have same : listening = endpoint := by simpa [start, TypingContext.endpoint, sender] using found
      exact .inr (.inl same.symm)
  obtain ⟨_, step, associated⟩ := start_associated.send_complete (fun _ => rfl) (fun a b => a.trans b)
    Tree.observes_functional validEndpoint_progress initial local_send (by decide) finite.balancedWith emptyFifos
  change SubsortedStep Eq ⟨.send, message⟩ (.branch (.ready (Global.channel message)) "Go" [] .end .nil) _ at step
  cases step with
  | send selected _ =>
    cases selected with
    | here => exact ⟨.send .here .nil, associated⟩
    | there impossible => cases impossible
  | underReady different _ => exact (different rfl).elim
  | anticipateSend _ different _ => exact (different rfl).elim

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
  have initial {role : Fin 2} {endpoint : Endpoint}
      (found : before.endpoint role = some endpoint) : validEndpoint endpoint := by
    by_cases sender : role = 0
    · have same : ended = endpoint := by simpa [before, TypingContext.endpoint, sender] using found
      exact .inl same.symm
    · have same : listening = endpoint := by simpa [before, TypingContext.endpoint, sender] using found
      exact .inr (.inl same.symm)
  have finite : FiniteRuntime pending := .pending .end
  obtain ⟨matched, residual, step, compared, associated⟩ :=
    head_send_preserves_association.2.complete (fun _ => rfl) (fun a b => a.trans b)
      Tree.observes_functional validEndpoint_progress initial local_receive (by decide) finite.balancedWith projectedFifos
  have sameChannel : Global.channel matched.communication = channel :=
    Scoped.Async.fifoChannel_eq_iff.mp compared.2.1.symm
  have consumed := (pending_receive_eq compared.1.symm sameChannel step).2.2
  exact ⟨matched, consumed ▸ step, compared, consumed ▸ associated⟩

private def reply : Communication (Fin 2) String Unit := ⟨1, 0, by decide, "Ack", []⟩
private def replyBody : Global (Fin 2) String Unit 1 :=
  .branch (Global.channel reply) "Ack" [] .end .nil
private def readyReply : Runtime := Scoped.Async.initial (.mu replyBody)
private def pendingReply : Runtime := .branch (.pending (Global.channel reply) 0) "Ack" [] .end .nil
private def awaitingReply : Runtime := .branch (.pending channel 0) "Go" [] readyReply .nil
private def afterReply : Runtime := .branch (.pending channel 0) "Go" [] pendingReply .nil
private def sendingReply : Endpoint := Tree.graft (.choice .send 0 ⟨"Ack", [], ended⟩ [])
private def receivingBeforeReply : Endpoint := Tree.graft (.choice .receive 0 ⟨"Go", [], sendingReply⟩ [])

/-- Ack can pass the pending Go and unfold the continuation. Cancellation
keeps the earlier receive in the projected endpoint and enqueues Ack. -/
example : SubsortedStep Eq ⟨.send, reply⟩ awaitingReply afterReply ∧
    ∃ endpoint, Projects Tree.observes (1 : Fin 2) afterReply [(0, ("Ack", []))] endpoint ∧
      ∃ continuation, Tree.observes endpoint (.choice .receive 0 ⟨"Go", [], continuation⟩ []) ∧
        Tree.observes continuation .end := by
  have atReply : Projects Tree.observes (1 : Fin 2) readyReply [] sendingReply :=
    .of_head (fun off => nomatch off) (fun _ => rfl) (.unfold .branch)
      (.readyActive (.readySend rfl) (Tree.head_graft _) (.refl _) (.cons (.terminated (Tree.head_graft _)) .nil))
  have projected : Projects Tree.observes (1 : Fin 2) awaitingReply [] receivingBeforeReply :=
    .of_head (fun off => nomatch off) (fun _ => rfl) .branch (.pendingReceiver rfl (Tree.head_graft _) atReply)
  have step : SubsortedStep Eq ⟨.send, reply⟩ awaitingReply afterReply :=
    .underPending (.inl rfl) (.unfold (.send .here .nil))
  have exposes : ExposesReadyThroughPending (Global.channel reply) awaitingReply :=
    .pending (.unfold .ready)
  have projectedFifo : Scoped.Async.ChannelProjection (Event.mk .send reply).toCfsm.channel awaitingReply [] :=
    .pending .here (.mu replyBody)
  obtain ⟨endpoint, projectedAfter, _⟩ := projected.send_sender_through_pending
    (canDiscard := fun _ _ => False) (history := []) exposes step (by decide) projectedFifo
  refine ⟨step, endpoint, projectedAfter, ?_⟩
  obtain ⟨_, _, _, exposed, view⟩ := projectedAfter.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | pendingSender same _ _ => exact (by decide : (1 : Fin 2) ≠ channel.sender) same |>.elim
  | pendingReceiver _ received child => exact ⟨_, received, child.heads.1 rfl⟩
  | pendingHidden _ inactive _ => exact (inactive rfl).elim

end Mpst.Examples.AsyncAssociation
