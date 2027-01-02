import Mpst.Scoped.Async.Association.Soundness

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

private def fallback : Communication (Fin 2) String Unit := ⟨0, 1, by decide, "Stop", []⟩
private def choiceReady : Runtime :=
  .branch (.ready channel) "Go" [] .end (.cons "Stop" [] .end .nil)
private def stopAlt : Local.Alternative String Unit Endpoint := ⟨"Stop", [], ended⟩
private def both (direction : Direction) (peer : Fin 2) : Head (Fin 2) String Unit Endpoint :=
  .choice direction peer ⟨"Go", [], ended⟩ [stopAlt]
private def listeningEither : Endpoint := Tree.graft (both .receive 0)
private def choiceContext : Context :=
  fun role => if role = 0 then some ([], sending) else some ([], listeningEither)

private theorem selects_go : AsyncSubSubsort Eq Tree.observes Tree.observes sending (Tree.graft (both .send 1)) := by
  have terminal : Local.SyncSub Tree.observes Tree.observes ended ended :=
    (Local.SyncSub.eq_1 _ _ _ _).mpr ⟨.end, .end, Tree.head_graft _, Tree.head_graft _, .end⟩
  have smaller : Local.SyncSub Tree.observes Tree.observes sending (Tree.graft (both .send 1)) := by
    refine (Local.SyncSub.eq_1 _ _ _ _).mpr ⟨sendHead, both .send 1, Tree.head_graft _, Tree.head_graft _, .send ?_⟩
    intro alt member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, List.mem_cons_self, rfl, rfl, terminal⟩
  exact AsyncSubSubsort.of_existing Eq (fun _ => rfl)
    (smaller.async Tree.observes_functional Tree.observes_functional)

private theorem choice_associated : AssociatedContext Eq Tree.observes Tree.observes choiceReady choiceContext := by
  have roles : ∀ role : Fin 2, role = 0 ∨ role = 1 := by decide
  have terminal : ∀ role : Fin 2, Projects Tree.observes role .end [] ended :=
    fun _ => .terminated (Tree.head_graft _)
  constructor
  · intro role _
    rcases roles role with rfl | rfl
    · refine ⟨([], sending), [], _, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) [], selects_go⟩
      exact .of_head (fun off => nomatch off) (fun _ => rfl) .branch
        (.readyActive (.readySend rfl) (Tree.head_graft _) (.refl _) (.cons (terminal 0) (.cons (terminal 0) .nil)))
    · refine ⟨([], listeningEither), [], _, rfl, ?_, SenderQueueSubtype.refl Eq (fun _ => rfl) [],
        exact_subtype listeningEither⟩
      exact .of_head (fun off => nomatch off) (fun _ => rfl) .branch
        (.readyActive (.readyReceive rfl) (Tree.head_graft _) (.refl _) (.cons (terminal 1) (.cons (terminal 1) .nil)))
  · intro role absent
    rcases roles role with rfl | rfl <;> cases absent

/-- The global Stop branch can step. Its associated context enables Go,
so existential soundness matches the context with the global Go branch. -/
theorem soundness_can_choose_go : ∃ localAction nextContext globalAction next,
    ContextStep Eq Tree.observes localAction choiceContext nextContext ∧
    SubsortedStep Eq globalAction choiceReady next ∧
    EventSubtype Eq localAction globalAction.toCfsm ∧
    AssociatedContext Eq Tree.observes Tree.observes next nextContext ∧
    globalAction.communication.label = "Go" := by
  let valid (type : Endpoint) : Prop := validEndpoint type ∨ type = listeningEither
  have progress (type : Endpoint) (holds : valid type) :
      ∃ head, Tree.observes type head ∧ (head.alternatives.map Local.Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next := by
    rcases holds with known | rfl
    · obtain ⟨head, seen, distinct, children⟩ := validEndpoint_progress type known
      exact ⟨head, seen, distinct, fun alt offered => .inl (children alt offered)⟩
    · refine ⟨both .receive 0, Tree.head_graft _, by decide, ?_⟩
      intro alt offered
      rcases List.mem_cons.mp offered with rfl | other
      · exact .inl (.inl rfl)
      · obtain rfl := List.mem_singleton.mp other
        exact .inl (.inl rfl)
  have initial {role : Fin 2} {endpoint : Endpoint}
      (present : choiceContext.endpoint role = some endpoint) : valid endpoint := by
    by_cases sender : role = 0
    · have same : sending = endpoint := by simpa [choiceContext, TypingContext.endpoint, sender] using present
      exact .inl (.inr (.inr same.symm))
    · have same : listeningEither = endpoint := by simpa [choiceContext, TypingContext.endpoint, sender] using present
      exact .inr same.symm
  have otherStep : SubsortedStep Eq ⟨.send, fallback⟩ choiceReady
      (.branch (.pending channel 0) "Stop" [] .end .nil) := .send (.there .here) .nil
  have finite : FiniteRuntime choiceReady := .ready .end (.cons .end .nil)
  have empty : Scoped.Async.QueueProjection choiceReady (fun _ => []) :=
    fun peer => .ready (fun _ => rfl) .end (.cons .end .nil)
  obtain ⟨localAction, nextContext, globalAction, next, contextStep, globalStep, compared, associated⟩ :=
    choice_associated.sound (fun _ => rfl) (fun a b => a.trans b) Tree.observes_functional progress initial
      otherStep (by decide) finite.balancedWith empty
  refine ⟨localAction, nextContext, globalAction, next, contextStep, globalStep, compared, associated, ?_⟩
  obtain ⟨endpoint, _, present, _, head, seen, step⟩ := contextStep.endpoints
  by_cases sender : localAction.subject = 0
  · have same : sending = endpoint := by simpa [choiceContext, TypingContext.endpoint, sender] using present
    subst endpoint
    obtain rfl := Tree.observes_functional seen (Tree.head_graft sendHead)
    have selected := Local.Head.Step.in_choice (event := (⟨localAction.direction, Scoped.Async.peer localAction,
      localAction.message.1, localAction.message.2⟩ : Local.Async.Action (Fin 2) String Unit)) step
    have label : localAction.message.1 = "Go" :=
      congrArg Local.Alternative.label (List.mem_singleton.mp selected.2.2)
    exact compared.2.2.1.symm.trans label
  · have same : listeningEither = endpoint := by simpa [choiceContext, TypingContext.endpoint, sender] using present
    subst endpoint
    obtain rfl := Tree.observes_functional seen (Tree.head_graft (both .receive 0))
    have selected := Local.Head.Step.in_choice (event := (⟨localAction.direction, Scoped.Async.peer localAction,
      localAction.message.1, localAction.message.2⟩ : Local.Async.Action (Fin 2) String Unit)) step
    obtain ⟨_, _, _, queued⟩ := contextStep.receive_fifo Eq Tree.observes selected.1
    have emptyQueue (role : Fin 2) : choiceContext.queues role = [] := by
      by_cases sender : role = 0 <;> simp [TypingContext.queues, choiceContext, sender]
    simp [SenderQueues.fifos, emptyQueue, messagesFor] at queued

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
