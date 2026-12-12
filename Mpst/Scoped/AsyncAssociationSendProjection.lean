import Mpst.Scoped.AsyncAssociationReceiveProjection
import Mpst.Scoped.AsyncAssociationReceiverSend
import Mpst.Scoped.AsyncAssociationSend
import Mpst.Scoped.AsyncAssociationSendContext
import Mpst.Scoped.AsyncAssociationSendOther
import Mpst.Scoped.AsyncAssociationSubtypingTransport
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Head Observe ObservedStep SyncSub)
open Local.Async (AsyncSubSubsort Prunes SendContext SendContextWith SyncSubSubsort SyncSubsortHead Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Act" => Local.Async.Action (Fin n) Label SortName

omit [DecidableEq Label] in
private theorem tree_sync_refl (reflexive : ∀ sort, subsort sort sort) (tree : T) :
    SyncSubSubsort subsort Tree.observes Tree.observes tree tree :=
  SyncSubSubsort.of_sync subsort reflexive
    (SyncSub.refl (invariant := fun _ => True) (fun state _ => ⟨state.head, rfl, fun _ _ => trivial⟩) trivial)

/-- A send that selects the head branch widens the projection of each
nonsender structurally and leaves its sender queue unchanged. At the
receiver the selected input uses the actual payload of the pending message. -/
theorem Projects.send_head_other (reflexive : ∀ sort, subsort sort sort)
    {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (other : role ≠ message.sender)
    (projected : Projects Tree.observes role (.branch (.ready (Global.channel message)) label sorts first rest)
      queue endpoint) :
    ∃ updated, Projects Tree.observes role
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) queue updated ∧
      SyncSubSubsort subsort Tree.observes Tree.observes endpoint updated := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible observed order paired =>
    cases visible with
    | readySend sender => exact (other sender).elim
    | readyReceive receiver =>
      obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
      have offered := order.mem_iff.mpr inMenu
      let head : Local.Head (Fin n) Label SortName T :=
        .choice .receive message.sender ⟨message.label, message.payloads, child⟩ []
      let updated := Tree.graft head
      refine ⟨updated, .of_head ?_ ?_ .branch (.pendingReceiver receiver (Tree.head_graft head) childProjection),
        SyncSubSubsort.of_heads subsort observed (Tree.head_graft head) ?_⟩
      · intro impossible
        simp [hasActingParticipant_pending, receiver] at impossible
      · intro empty
        exact childProjection.heads.2.1 (by simpa [hasQueuedSender_pending, other, Global.channel] using empty)
      · apply SyncSubsortHead.receive
        intro alt present
        have same : alt = ⟨message.label, message.payloads, child⟩ := List.mem_singleton.mp present
        cases same
        exact ⟨_, offered, rfl, payload, tree_sync_refl reflexive child⟩
  | readyHidden sender receiver paired merged =>
    obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
    refine ⟨child, .of_head ?_ ?_ .branch (.pendingHidden sender receiver childProjection),
      SyncSubSubsort.of_sync subsort reflexive (merged.lower ?_).sync⟩
    · intro inactive
      exact childProjection.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact childProjection.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
    · exact List.mem_map_of_mem inMenu

/-- When the global send selects its head choice, every previously
associated nonsender has an associated entry afterward. -/
theorem RoleAssociated.send_head_other
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (other : role ≠ message.sender)
    (associated : RoleAssociated subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before role)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after) :
    RoleAssociated subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after role := by
  obtain ⟨entry, queue, endpoint, atEntry, projected, queues, typed⟩ := associated
  obtain ⟨updated, afterProjection, widened⟩ := projected.send_head_other reflexive selected payload other
  have sameType := moved.unchanged role other
  have sameQueue : QueueCongruent (after.queues role) (before.queues role) := by
    simpa [Event.toCfsm, other] using moved.send_queues_congr rfl role
  cases final : after role with
  | none =>
    have sameDomain := moved.same_domain subsort observe role
    simp [atEntry, final] at sameDomain
  | some finalEntry =>
    have localType : finalEntry.2 = entry.2 := by
      simpa [TypingContext.endpoint, atEntry, final] using sameType
    have senderQueue : QueueCongruent finalEntry.1 entry.1 := by
      simpa [TypingContext.queues, atEntry, final] using sameQueue
    exact ⟨finalEntry, queue, updated, final, afterProjection, queues.congr subsort senderQueue .refl,
      localType.symm ▸ typed.transport_right subsort Tree.observes_functional transitive widened⟩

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

/-- A head send gives a cancellation witness starting with empty history. -/
theorem Projects.send_head_sender
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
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
      SendContext subsort Tree.observes message.receiver message.label message.payloads endpoint updated := by
  exact projected.send_head_sender_with selected payload distinct fifo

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

private theorem RoleAssociated.send_sender_of_residual_queue
    (reflexive : ∀ sort, subsort sort sort)
    {Endpoint Projected : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint}
    (associated : RoleAssociated subsort observe projectionObserve global before message.sender)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (update : ∀ {queue endpoint source continuation},
      Projects projectionObserve message.sender global queue endpoint →
      AsyncSubSubsort subsort observe projectionObserve source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      ∃ updatedQueue updated, Projects projectionObserve message.sender residual updatedQueue updated ∧
        QueueCongruent updatedQueue (queue ++ [(message.receiver, (message.label, message.payloads))]) ∧
        AsyncSubSubsort subsort observe projectionObserve continuation updated) :
    RoleAssociated subsort observe projectionObserve residual after message.sender := by
  obtain ⟨entry, queue, endpoint, atEntry, projected, queues, typed⟩ := associated
  obtain ⟨source, continuation, atSource, atNext, sends⟩ := moved.endpoints
  change before.endpoint message.sender = some source at atSource
  change after.endpoint message.sender = some continuation at atNext
  have current : source = entry.2 := by simpa [TypingContext.endpoint, atEntry] using atSource.symm
  subst source
  obtain ⟨updatedQueue, updated, projectedAfter, queueAfter, refined⟩ := update projected typed sends
  exact RoleAssociated.of_send reflexive moved atEntry atNext queues projectedAfter queueAfter refined

/-- To transport sender association through a matched send, it suffices to
find a projected endpoint for the residual that bounds the local continuation.
The two FIFO steps establish the queue comparison. -/
theorem RoleAssociated.send_sender_of_projection
    (reflexive : ∀ sort, subsort sort sort)
    {Endpoint Projected : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : RoleAssociated subsort observe projectionObserve global before message.sender)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (fifo : QueueProjection global queues)
    (update : ∀ {queue endpoint source continuation},
      Projects projectionObserve message.sender global queue endpoint →
      AsyncSubSubsort subsort observe projectionObserve source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      ∃ updatedQueue updated, Projects projectionObserve message.sender residual updatedQueue updated ∧
        AsyncSubSubsort subsort observe projectionObserve continuation updated) :
    RoleAssociated subsort observe projectionObserve residual after message.sender := by
  apply associated.send_sender_of_residual_queue reflexive moved
  intro _ _ _ _ projected typed sends
  obtain ⟨queue, updated, projectedAfter, refined⟩ := update projected typed sends
  exact ⟨queue, updated, projectedAfter, projected.send_queue projectedAfter fifo globalStep, refined⟩

private theorem RoleAssociated.send_head_sender
    (reflexive : ∀ sort, subsort sort sort)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (associated : RoleAssociated subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before message.sender)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    RoleAssociated subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after message.sender := by
  apply associated.send_sender_of_residual_queue reflexive moved
  intro _ _ _ _ projected typed sends
  obtain ⟨updated, afterProjection, cut⟩ := projected.send_head_sender selected payload distinct fifo
  have refined := cut.residual_subtype subsort Tree.observes message.receiver message.label message.payloads
    Tree.observes_functional (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
    typed sends trivial
  exact ⟨_, updated, afterProjection, .refl, refined⟩

/-- The associated context is preserved when both sends select a branch
of the global head. This includes entries for roles which have departed. -/
theorem AssociatedContext.send_head_preserves
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (associated : AssociatedContext subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree) :
    AssociatedContext subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after := by
  have globalStep := StepWith.send (accepts := PayloadSubsort subsort) selected payload
  have preserves {role : Fin n} (present : hasParticipant role
        (.branch (.ready (Global.channel message)) label sorts first rest) = true) :
      RoleAssociated subsort observe Tree.observes
        (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after role := by
    by_cases sender : role = message.sender
    · subst role
      exact (associated.associated _ present).send_head_sender reflexive selected payload moved distinct fifo
    · exact (associated.associated _ present).send_head_other reflexive transitive selected payload sender moved
  refine ⟨?_, ?_⟩
  · intro role present
    apply preserves
    apply Bool.eq_true_of_ne_false
    intro absent
    cases (globalStep.preserves_absent role absent).symm.trans present
  · intro role off entry found
    by_cases present : hasParticipant role (.branch (.ready (Global.channel message)) label sorts first rest) = true
    · exact (preserves present).idle_of_absent off found (afterPrunes found)
    · have other : role ≠ message.sender := by
        intro same
        subst role
        apply present
        rw [hasParticipant_split]
        exact Bool.or_eq_true_iff.mpr (.inl
          (hasActingParticipant_of_participates (.ready (.inl rfl))))
      have unchanged := moved.unchanged role other
      have queues := moved.send_queues_congr rfl role
      cases original : before role with
      | none =>
        have sameDomain := moved.same_domain subsort observe role
        simp [original, found] at sameDomain
      | some initial =>
        obtain ⟨empty, ended⟩ := associated.idleOutside role (Bool.eq_false_iff.mpr present) initial original
        have sameType : entry.2 = initial.2 := by simpa [TypingContext.endpoint, found, original] using unchanged
        refine ⟨QueueCongruent.eq_nil ?_ rfl, sameType.symm ▸ ended⟩
        simpa [TypingContext.queues, Event.toCfsm, found, original, empty, other] using queues

/-- A local send on the channel at the head of an associated global type
matches a global send with the same actual payload and preserves association. -/
theorem AssociatedContext.send_head_complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {message : Communication (Fin n) Label SortName} {label : Label} {sorts : List SortName}
    {first : R} {rest : B} {before after : TypingContext n Label SortName Endpoint}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (balanced : BalancedWith (PayloadSubsort subsort) (.branch (.ready (Global.channel message)) label sorts first rest))
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩
      (.branch (.ready (Global.channel message)) label sorts first rest) residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  have afterPrunes {role : Fin n} {entry : ContextEntry n Label SortName Endpoint}
      (present : after role = some entry) : ∃ tree, Prunes .send observe entry.2 tree :=
    Prunes.exists_of_progress progress .send
      (moved.valid_endpoints functional progress initial (role := role) (by simp [TypingContext.endpoint, present]))
  obtain ⟨_, globalStep⟩ := AssociatedContext.match_send functional Tree.observes_functional reflexive
    (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) (fun _ => trivial)
    (fun available => Prunes.exists_of_progress progress .send
      (moved.valid_endpoints functional progress initial available))
    balanced associated moved rfl
  change SubsortedStep subsort ⟨.send, message⟩ _ _ at globalStep
  cases globalStep with
  | send chosen payload =>
    exact ⟨_, .send chosen payload,
      associated.send_head_preserves reflexive transitive chosen payload moved distinct fifo afterPrunes⟩
  | underReady different _ => exact (different rfl).elim
  | anticipateSend _ different _ => exact (different rfl).elim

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

/-- A matching global send preserves association once the sender's local
continuation refines a projection of the residual protocol. -/
theorem AssociatedContext.send_preserves_of_sender_projection
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional)
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree)
    (update : ∀ {queue endpoint source continuation},
      Projects Tree.observes message.sender global queue endpoint →
      AsyncSubSubsort subsort observe Tree.observes source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      ∃ updatedQueue updated, Projects Tree.observes message.sender residual updatedQueue updated ∧
        AsyncSubSubsort subsort observe Tree.observes continuation updated) :
    AssociatedContext subsort observe Tree.observes residual after := by
  have subject : hasParticipant message.sender global = true :=
    IdleOutside.subject_participates subsort observe functional associated.idleOutside moved
  have sender := (associated.associated message.sender subject).send_sender_of_projection
    reflexive moved globalStep fifo update
  exact associated.send_preserves_of_sender reflexive transitive moved globalStep distinct balanced fifo afterPrunes sender

/-- Association is preserved by a matched send after its sender has
anticipated the first ready interaction over pending messages. -/
theorem AssociatedContext.send_preserves_through_pending
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional)
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (exposes : ExposesReadyThroughPending (Global.channel message) global)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree) :
    AssociatedContext subsort observe Tree.observes residual after := by
  apply associated.send_preserves_of_sender_projection reflexive transitive functional moved globalStep
    distinct balanced fifo afterPrunes
  intro queue endpoint source continuation projected typed sends
  obtain ⟨updated, projectedAfter, cut⟩ := projected.send_sender_through_pending
    (canDiscard := fun _ state => ¬ Local.Async.OutputContext subsort Tree.observes message.receiver
      message.label message.payloads state) (history := []) exposes globalStep distinct (fifo _)
  have context : SendContext subsort Tree.observes message.receiver message.label message.payloads endpoint updated := cut
  exact ⟨_, updated, projectedAfter, context.residual_subtype subsort Tree.observes message.receiver message.label
    message.payloads Tree.observes_functional (valid := fun _ => True)
    (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) typed sends trivial⟩

/-- Sends are complete when the first ready interaction is on the selected
channel. The matching global step can pass pending messages and unfold recursion. -/
theorem AssociatedContext.send_complete_through_pending
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ state, valid state → ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {message : Communication (Fin n) Label SortName} {global : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (exposes : ExposesReadyThroughPending (Global.channel message) global)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  have prunes {role continuation} (present : after.endpoint role = some continuation) :
      ∃ tree, Prunes .send observe continuation tree :=
    Prunes.exists_of_progress progress .send (moved.valid_endpoints functional progress initial present)
  obtain ⟨residual, globalStep⟩ := AssociatedContext.match_send functional Tree.observes_functional reflexive
    (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) (fun _ => trivial)
    (fun present => prunes present) balanced associated moved rfl
  exact ⟨residual, globalStep, associated.send_preserves_through_pending reflexive transitive functional
    moved globalStep exposes distinct balanced fifo
      (fun {role _} present => prunes (role := role) (by simp [TypingContext.endpoint, present]))⟩

end Mpst.Scoped.Async.Association
