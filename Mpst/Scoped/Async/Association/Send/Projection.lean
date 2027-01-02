import Mpst.Scoped.Async.Association.Receive.Projection
import Mpst.Scoped.Async.Association.Receive.ReceiverSend
import Mpst.Scoped.Async.Association.Send.Step
import Mpst.Scoped.Async.Association.Send.Context
import Mpst.Scoped.Async.Association.Send.Other
import Mpst.Scoped.Async.Association.Variance.SubtypingTransport
import Mpst.Scoped.Graph.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Local (Alternative Head Observe)
open Local.Async (AsyncSubSubsort Prunes SendContextWith Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Act" => Local.Async.Action (Fin n) Label SortName

/-- Project a send at the global head onto its sender. The projection
records the actual payload, and the local continuation removes the
selected send. The recipient FIFO was empty at the ready interaction. -/
theorem Projects.send_head_sender_with
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T} {history : List Act} {canDiscard : List Act → T → Prop}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (projected : Projects Tree.observes message.sender
      (.branch (.ready (Global.channel message)) label sorts first rest) queue endpoint)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    ∃ updated, Projects Tree.observes message.sender
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
      (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canDiscard history endpoint updated := by
  have empty := projected.agrees_on_channel fifo
  have readyEmpty : messages = [] := by
    cases fifo with
    | ready empty _ _ => exact empty rfl
  rw [readyEmpty] at empty
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible observed order paired =>
    cases visible with
    | readyReceive receiver => exact (message.distinct receiver).elim
    | readySend _ =>
      obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
      have offered := order.mem_iff.mpr inMenu
      have labels := (order.map Alternative.label).nodup_iff.mpr (show _ from
        paired.labels.symm ▸ of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp distinct).1).1)
      refine ⟨child, .of_head ?_ ?_ .branch
        (.pendingSender rfl (append_eq_cons_of_empty_fifo empty) childProjection),
        .send observed labels offered rfl payload⟩
      · intro inactive
        exact childProjection.heads.1 (by simpa [hasActingParticipant_pending, Global.channel, message.distinct] using inactive)
      · intro impossible
        simp [hasQueuedSender_pending, Global.channel] at impossible
  | readyHidden sender _ _ _ => exact (sender rfl).elim

/-- Carry selected-output cancellation through an earlier in-flight
message. A pending receive extends the cancellation history. An earlier
message queued by this sender stays ahead of the new send. -/
theorem Projects.send_under_pending_sender_with
    {message : Communication (Fin n) Label SortName}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first next : R}
    {queue : Q} {endpoint : T} {history : List Act} {canDiscard : List Act → T → Prop}
    (projected : Projects Tree.observes message.sender (.branch (.pending channel 0) label sorts first .nil)
      queue endpoint)
    (childUpdate : ∀ {tail original}, Projects Tree.observes message.sender first tail original →
      ∃ updated, Projects Tree.observes message.sender next
          (tail ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
        SendContextWith subsort Tree.observes message.receiver message.label message.payloads canDiscard
          (if message.sender = channel.receiver then history ++ [⟨.receive, channel.sender, label, sorts⟩]
            else history) original updated) :
    ∃ updated, Projects Tree.observes message.sender (.branch (.pending channel 0) label sorts next .nil)
        (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canDiscard
        history endpoint updated := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | pendingSender sender queued child =>
    have other : message.sender ≠ channel.receiver := fun same => channel.distinct (sender.symm.trans same)
    obtain ⟨updated, continues, cancelled⟩ := childUpdate child
    refine ⟨updated, .of_head ?_ ?_ .branch
      (.pendingSender sender (queued.snoc _) continues), by simpa [other] using cancelled⟩
    · intro inactive
      exact continues.heads.1 (by simpa [hasActingParticipant_pending, other] using inactive)
    · intro impossible
      simp [hasQueuedSender_pending, sender] at impossible
  | pendingReceiver receiver seen child =>
    rename_i original
    have other : message.sender ≠ channel.sender := fun same => channel.distinct (same.symm.trans receiver)
    obtain ⟨updated, continues, cancelled⟩ := childUpdate child
    let head : Head (Fin n) Label SortName T := .choice .receive channel.sender ⟨label, sorts, updated⟩ []
    have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
    refine ⟨Tree.graft head, .of_head ?_ ?_ .branch (.pendingReceiver receiver shown continues), ?_⟩
    · intro impossible
      simp [hasActingParticipant_pending, receiver] at impossible
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, other] using empty)
    · apply SendContextWith.earlierInput (fun _ => updated) seen shown
      intro alt present
      obtain rfl := List.mem_singleton.mp present
      simpa [receiver] using cancelled
  | pendingHidden sender receiver child =>
    obtain ⟨updated, continues, cancelled⟩ := childUpdate child
    refine ⟨updated, .of_head ?_ ?_ .branch (.pendingHidden sender receiver continues),
      by simpa [receiver] using cancelled⟩
    · intro inactive
      exact continues.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)

/-- The first ready interaction, after unfolding and passing en-route
messages, is on this channel. -/
inductive ExposesReadyThroughPending (channel : Channel (Fin n)) : R → Prop where
  | ready : ExposesReadyThroughPending channel (.branch (.ready channel) label sorts first rest)
  | unfold : ExposesReadyThroughPending channel body.unfold → ExposesReadyThroughPending channel (.mu body)
  | pending : ExposesReadyThroughPending channel first →
      ExposesReadyThroughPending channel (.branch (.pending earlier 0) label sorts first .nil)

/-- A send at the first ready interaction cancels in the sender projection
through any intervening en-route messages and recursive unfoldings. -/
theorem Projects.send_sender_through_pending
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {queue : Q} {endpoint : T} {messages : List (Label × List SortName)}
    {history : List Act} {canDiscard : List Act → T → Prop}
    (projected : Projects Tree.observes message.sender global queue endpoint)
    (exposes : ExposesReadyThroughPending (Global.channel message) global)
    (moved : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (distinct : global.distinctLabels)
    (fifo : ChannelProjection (Event.mk .send message).toCfsm.channel global messages) :
    ∃ updated, Projects Tree.observes message.sender residual
        (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canDiscard history endpoint updated := by
  change StepWith (PayloadSubsort subsort) (Event.mk .send message) global residual at moved
  induction exposes generalizing residual queue endpoint messages history with
  | ready =>
    cases moved with
    | send chosen payload => exact projected.send_head_sender_with chosen payload distinct fifo
    | underReady different _ => exact (different rfl).elim
    | anticipateSend _ different _ => exact (different rfl).elim
  | unfold exposes ih =>
    cases moved with
    | unfold moved =>
      cases fifo with
      | mu source =>
        exact ih projected.unfold (Term.distinctLabels_unfold distinct)
          (initial_unfold source ▸ initial_projects_channel _ source.unfold) moved
  | pending exposes ih =>
    cases moved with
    | underPending _ moved =>
      cases fifo with
      | pending chosen continues =>
        cases chosen
        exact projected.send_under_pending_sender_with (fun child =>
          ih child (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp distinct).1).2 continues moved)

/-- Pack the post-send endpoint and queue witnesses into a sender entry. -/
theorem RoleAssociated.of_send
    (reflexive : ∀ sort, subsort sort sort)
    {Endpoint Projected : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {message : Communication (Fin n) Label SortName} {residual : R}
    {before after : TypingContext n Label SortName Endpoint} {entry : ContextEntry n Label SortName Endpoint}
    {queue updatedQueue : Q} {continuation : Endpoint} {updated : Projected}
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (atEntry : before message.sender = some entry) (atNext : after.endpoint message.sender = some continuation)
    (queues : SenderQueueSubtype subsort entry.1 queue)
    (projectedAfter : Projects projectionObserve message.sender residual updatedQueue updated)
    (queueAfter : QueueCongruent updatedQueue (queue ++ [(message.receiver, (message.label, message.payloads))]))
    (refined : AsyncSubSubsort subsort observe projectionObserve continuation updated) :
    RoleAssociated subsort observe projectionObserve residual after message.sender := by
  cases final : after message.sender with
  | none => simp [TypingContext.endpoint, final] at atNext
  | some finalEntry =>
    have localType : finalEntry.2 = continuation := by
      simpa [TypingContext.endpoint, final] using atNext
    have sameQueue := moved.send_queues_congr rfl message.sender
    have senderQueue : QueueCongruent finalEntry.1 (entry.1 ++ [(message.receiver, (message.label, message.payloads))]) := by
      simpa [TypingContext.queues, Event.toCfsm, atEntry, final] using sameQueue
    exact ⟨finalEntry, updatedQueue, updated, final, projectedAfter,
      (queues.snoc subsort _ reflexive).congr subsort senderQueue queueAfter, localType.symm ▸ refined⟩

/-- A matched send preserves the context once the residual sender entry
is associated. -/
theorem AssociatedContext.send_preserves_of_sender
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree)
    (sender : RoleAssociated subsort observe Tree.observes residual after message.sender) :
    AssociatedContext subsort observe Tree.observes residual after := by
  obtain ⟨receiver, receiverPresent⟩ := associated.send_preserves_receiver
    reflexive transitive moved globalStep distinct balanced fifo
  have senderPresent : hasParticipant message.sender residual = true := by
    let event := (Event.mk .send message).toCfsm
    obtain ⟨_, queueStep, projectedFifos⟩ := step_projects_queues globalStep fifo
    obtain ⟨_, _, _, _, projection, _, _⟩ := sender
    have contents := projection.agrees_on_channel (projectedFifos event.channel)
    have sent : _ = queues event.channel ++ [event.message] := queueStep.1
    rw [sent] at contents
    apply Bool.eq_true_of_ne_false
    intro absent
    rw [hasParticipant_split] at absent
    have empty := projection.heads.2.1 (Bool.or_eq_false_iff.mp absent).2
    simp [empty, messagesFor] at contents
  constructor
  · intro role present
    by_cases senderRole : role = message.sender
    · subst role
      exact sender
    · by_cases receiverRole : role = message.receiver
      · subst role
        exact receiver
      · exact associated.send_preserves_bystander reflexive transitive distinct balanced moved globalStep rfl
          senderRole receiverRole present
  · intro role absent entry found
    have otherSender : role ≠ message.sender := fun same => by subst role; simp [senderPresent] at absent
    have otherReceiver : role ≠ message.receiver := fun same => by subst role; simp [receiverPresent] at absent
    exact associated.send_idle_bystander reflexive transitive distinct balanced moved globalStep rfl
      otherSender otherReceiver absent found (afterPrunes found)

end Mpst.Scoped.Async.Association
