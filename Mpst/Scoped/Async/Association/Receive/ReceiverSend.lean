import Mpst.Scoped.Async.Association.Receive.Payload
import Mpst.Scoped.Async.Association.Queues.Projection
import Mpst.Scoped.Async.Association.Projection.Retained
import Mpst.Scoped.Async.Association.Projection.Labels
import Mpst.Scoped.Graph.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative HalfSub Head Observe FullMerge)
open Local.Async (Tree queuedReceivePayload queuedReceivePayload_matched receiveIndexAfter receivePayloadAt)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Alt" => Alternative Label SortName T
local notation "Action" => Event (Fin n) Label SortName
local notation "Message" => Label × List SortName

/-- The projection of a selected head send at its receiver lies above
the original projection after editing its first receive from the sender.
The selected branch has the actual payload and its original continuation. -/
theorem Projects.send_head_receiver_edit {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (projected : Projects Tree.observes message.receiver
      (.branch (.ready (Global.channel message)) label sorts first rest) queue endpoint) :
    ∃ updated, Projects Tree.observes message.receiver
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) queue updated ∧
      HalfSub Tree.observes Tree.observes
        (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads) (some 0)) updated ∧
      (endpoint.DistinctLabels → updated.DistinctLabels) := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible observed order paired =>
    cases visible with
    | readySend impossible => exact (message.distinct impossible.symm).elim
    | readyReceive _ =>
      rename_i localFirst localRest _ _
      obtain ⟨child, member, childProjection⟩ := MenuMatches.chosen_at paired selected
      have offered := order.mem_iff.mpr member
      let edit := queuedReceivePayload subsort message.label message.payloads
      let head : Head (Fin n) Label SortName T :=
        .choice .receive message.sender ⟨message.label, message.payloads, child⟩ []
      let updated := Tree.graft head
      let rewrite : Alternative Label SortName T → Alternative Label SortName T :=
        fun alt => ⟨alt.label, edit alt.label alt.sorts, alt.next⟩
      have edited :
          Tree.observes (endpoint.editReceiveAt message.sender edit (some 0))
            (.choice .receive message.sender (rewrite localFirst) (localRest.map rewrite)) := by
        simpa [Global.channel, receivePayloadAt, receiveIndexAfter, rewrite] using
          Tree.editReceiveAt_choice message.sender edit (some 0) observed
      refine ⟨updated, .of_head ?_ ?_ .branch (.pendingReceiver rfl (Tree.head_graft head) childProjection),
        HalfSub.of_heads edited (Tree.head_graft head) (.receive ?_), ?_⟩
      · intro impossible
        simp [hasActingParticipant_pending, Global.channel] at impossible
      · intro empty
        exact childProjection.heads.2.1
          (by simpa [hasQueuedSender_pending, Global.channel, Ne.symm message.distinct] using empty)
      · intro alt present
        obtain rfl := List.mem_singleton.mp present
        have kept := List.mem_map_of_mem (f := rewrite) offered
        have same : rewrite ⟨message.label, declared, child⟩ = ⟨message.label, message.payloads, child⟩ := by
          simp [rewrite, edit, queuedReceivePayload_matched subsort payload]
        exact ⟨_, same ▸ kept, rfl, rfl, HalfSub.refl
          (invariant := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) trivial⟩
      · intro valid
        refine Tree.DistinctLabels.of_head (Tree.head_graft head) (by simp [head, Head.alternatives]) ?_
        intro alt member
        change alt ∈ [⟨message.label, message.payloads, child⟩] at member
        obtain rfl := List.mem_singleton.mp member
        exact (valid.heads observed).2 ⟨message.label, declared, child⟩ offered
  | readyHidden _ impossible _ _ => exact (impossible rfl).elim

omit [DecidableEq Label] in
private theorem pending_receive_index {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    (receiver : message.receiver = channel.receiver) (label : Label) (sorts : List SortName)
    (messages : List (Label × List SortName)) :
    let tracked := (Event.mk .send message).toCfsm.channel
    let index := some (prependMessage tracked (fifoChannel channel) (label, sorts) messages).length
    receiveIndexAfter message.sender index .receive channel.sender = some messages.length ∧
    ∀ (edit : Label → List SortName → List SortName) name payload,
      receivePayloadAt message.sender edit index .receive channel.sender name payload = payload := by
  intro tracked index
  have same : tracked = fifoChannel channel ↔ channel.sender = message.sender := by
    change (Event.mk .send message).toCfsm.channel = fifoChannel channel ↔ _
    cases message
    cases channel
    simp_all [Event.toCfsm, fifoChannel, Cfsm.Channel.mk.injEq, eq_comm]
  by_cases sender : channel.sender = message.sender
  · simp [index, prependMessage, same.mpr sender, sender, receiveIndexAfter, receivePayloadAt]
  · have different : tracked ≠ fifoChannel channel := fun equal => sender (same.mp equal)
    simp [index, prependMessage, different, sender, receiveIndexAfter, receivePayloadAt]

/-- A pending prefix keeps its own received payload. The edit for a
newer send advances past that prefix exactly when both messages use
the same FIFO. A prefix invisible to the role leaves the index alone. -/
theorem Projects.send_under_pending_receiver_edit {message : Communication (Fin n) Label SortName}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first next : R}
    {queue : Q} {endpoint : T} {messages : List (Label × List SortName)}
    (projected : Projects Tree.observes message.receiver (.branch (.pending channel 0) label sorts first .nil) queue endpoint)
    (valid : endpoint.DistinctLabels)
    (childUpdate : ∀ {tail original}, Projects Tree.observes message.receiver first tail original → original.DistinctLabels →
      ∃ updated, Projects Tree.observes message.receiver next tail updated ∧
        HalfSub Tree.observes Tree.observes
          (original.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
            (some messages.length)) updated ∧ updated.DistinctLabels) :
    ∃ updated, Projects Tree.observes message.receiver (.branch (.pending channel 0) label sorts next .nil) queue updated ∧
      HalfSub Tree.observes Tree.observes
        (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
          (some (prependMessage (Event.mk .send message).toCfsm.channel (fifoChannel channel) (label, sorts) messages).length))
        updated ∧ updated.DistinctLabels := by
  let tracked := (Event.mk .send message).toCfsm.channel
  let edit := queuedReceivePayload subsort message.label message.payloads
  let index := some (prependMessage tracked (fifoChannel channel) (label, sorts) messages).length
  have sameReceiver (same : tracked = fifoChannel channel) : message.receiver = channel.receiver :=
    congrArg Cfsm.Channel.receiver same
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | pendingSender sender queued child =>
    have different : tracked ≠ fifoChannel channel := fun equal => channel.distinct (sender.symm.trans (sameReceiver equal))
    obtain ⟨updated, continues, below, validAfter⟩ := childUpdate child valid
    refine ⟨updated, .of_head ?_ ?_ .branch (.pendingSender sender queued continues), ?_, validAfter⟩
    · intro inactive
      rw [hasActingParticipant_pending] at inactive
      exact continues.heads.1 (Bool.or_eq_false_iff.mp inactive).2
    · intro impossible
      simp [hasQueuedSender_pending, sender] at impossible
    · change HalfSub Tree.observes Tree.observes (endpoint.editReceiveAt message.sender edit index) _
      simpa only [index, prependMessage, ite_eq_right different] using below
  | pendingReceiver receiver seen child =>
    rename_i original
    obtain ⟨updated, continues, below, validAfter⟩ := childUpdate child ((valid.heads seen).2 _ List.mem_cons_self)
    let head : Head (Fin n) Label SortName T := .choice .receive channel.sender ⟨label, sorts, updated⟩ []
    have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
    have notSender : message.receiver ≠ channel.sender := fun sender => channel.distinct (sender.symm.trans receiver)
    obtain ⟨remaining, keptPayload⟩ := pending_receive_index (message := message) receiver label sorts messages
    have edited : Tree.observes (endpoint.editReceiveAt message.sender edit index)
        (.choice .receive channel.sender ⟨label, sorts, original.editReceiveAt message.sender edit (some messages.length)⟩ []) := by
      simpa only [index, tracked, keptPayload, remaining, List.map_nil] using
        Tree.editReceiveAt_choice message.sender edit index seen
    refine ⟨Tree.graft head, .of_head ?_ ?_ .branch (.pendingReceiver receiver shown continues),
      HalfSub.of_heads edited shown (.receive ?_), ?_⟩
    · intro impossible
      simp [hasActingParticipant_pending, receiver] at impossible
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, notSender] using empty)
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨_, List.mem_cons_self, rfl, rfl, below⟩
    · refine Tree.DistinctLabels.of_head shown (by simp [head, Head.alternatives]) ?_
      intro alt present
      change alt ∈ [⟨label, sorts, updated⟩] at present
      obtain rfl := List.mem_singleton.mp present
      exact validAfter
  | pendingHidden sender receiver child =>
    have different : tracked ≠ fifoChannel channel := fun equal => receiver (sameReceiver equal)
    obtain ⟨updated, continues, below, validAfter⟩ := childUpdate child valid
    refine ⟨updated, .of_head ?_ ?_ .branch (.pendingHidden sender receiver continues), ?_, validAfter⟩
    · intro inactive
      exact continues.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
    · change HalfSub Tree.observes Tree.observes (endpoint.editReceiveAt message.sender edit index) _
      simpa only [index, prependMessage, ite_eq_right different] using below

private noncomputable def receiverEdit (subsort : SortName → SortName → Prop)
    (message : Communication (Fin n) Label SortName) (messages : List Message) (endpoint : T) : T :=
  endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads) (some messages.length)

private theorem receiver_ready_edit {message : Communication (Fin n) Label SortName}
    {channel : Channel (Fin n)} {label kept : Label} {sorts newSorts : List SortName}
    {first next : R} {tail rest : B} {queue : Q} {endpoint : T} {messages : List Message} {canDiscard : Bool}
    (outside : (Event.mk .send message).toCfsm.channel ≠ fifoChannel channel)
    (keepOutputs : message.receiver = channel.sender → canDiscard = false)
    (projected : Projects Tree.observes message.receiver (.branch (.ready channel) label sorts first tail) queue endpoint)
    (valid : endpoint.DistinctLabels)
    (advance : ∀ {menu : List Alt},
      MenuMatches (fun next state => Projects Tree.observes message.receiver next queue state)
        menu (.cons label sorts first tail) →
      (∀ alt ∈ menu, Tree.DistinctLabels alt.next) →
      RetainedProjections message.receiver queue menu (.cons kept newSorts next rest) canDiscard
        (receiverEdit subsort message messages)) :
    ∃ updatedType, Projects Tree.observes message.receiver (.branch (.ready channel) kept newSorts next rest) queue updatedType ∧
      HalfSub Tree.observes Tree.observes (receiverEdit subsort message messages endpoint) updatedType ∧
      updatedType.DistinctLabels := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible seen order paired =>
    have children := fun alt member => (valid.heads seen).2 alt (order.mem_iff.mpr member)
    have editedValid : (receiverEdit subsort message messages endpoint).DistinctLabels :=
      valid.editReceiveAt _ _ _
    have edited := Tree.editReceiveAt_choice message.sender
      (queuedReceivePayload subsort message.label message.payloads) (some messages.length) seen
    cases visible with
    | readySend sender =>
      apply RetainedProjections.visible_from (.readySend sender) ?_ order editedValid (fun _ => keepOutputs sender)
        (advance paired children)
      simpa [receiverEdit, receivePayloadAt, receiveIndexAfter, Alternative.map] using! edited
    | readyReceive receiver =>
      have otherSender : channel.sender ≠ message.sender := by
        intro sender
        apply outside
        cases message
        cases channel
        simp_all [Event.toCfsm, fifoChannel]
      apply RetainedProjections.visible_from (.readyReceive receiver) ?_ order editedValid
        (fun impossible => nomatch impossible) (advance paired children)
      simpa [receiverEdit, receivePayloadAt, receiveIndexAfter, Alternative.map, otherSender] using! edited
  | readyHidden sender receiver paired merged =>
    have children (alt : Alt) (present : alt ∈ _) : alt.next.DistinctLabels :=
      merged.distinct_trees.2 alt.next (List.mem_map_of_mem present)
    apply RetainedProjections.hidden_from sender receiver ?_ (advance paired children)
    intro operands nonempty validOperands bounds
    obtain ⟨result, newMerge, below, _⟩ := merged.rebuild_after_receive_edit message.sender
      (queuedReceivePayload subsort message.label message.payloads) (some messages.length) nonempty validOperands bounds
    exact ⟨result, newMerge, below⟩

/-- Any variance-aware global send gives the receiver a new projection.
The receiver's old projection, with the payload at the next position on
this FIFO edited, is below the new projection under half subtyping. -/
theorem Projects.send_receiver_edit {message : Communication (Fin n) Label SortName}
    {before after : R} {queue : Q} {endpoint : T} {messages : List Message}
    (projected : Projects Tree.observes message.receiver before queue endpoint)
    (valid : endpoint.DistinctLabels)
    (moved : SubsortedStep subsort ⟨.send, message⟩ before after)
    (fifo : ChannelProjection (Event.mk .send message).toCfsm.channel before messages) :
    ∃ updatedType, Projects Tree.observes message.receiver after queue updatedType ∧
      HalfSub Tree.observes Tree.observes
        (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
          (some messages.length)) updatedType ∧
      updatedType.DistinctLabels := by
  have preserve : ∀ {event before after}, StepWith (PayloadSubsort subsort) event before after →
      ∀ {message}, event = ⟨.send, message⟩ →
      ∀ {messages : List Message} {queue : Q} {endpoint : T},
        ChannelProjection (Event.mk .send message).toCfsm.channel before messages →
        Projects Tree.observes message.receiver before queue endpoint → endpoint.DistinctLabels →
        ∃ updatedType, Projects Tree.observes message.receiver after queue updatedType ∧
          HalfSub Tree.observes Tree.observes (receiverEdit subsort message messages endpoint) updatedType ∧
          updatedType.DistinctLabels := by
    intro event before after moved
    refine StepWith.rec
      (motive_1 := fun event before after _ => ∀ {message}, event = ⟨.send, message⟩ →
        ∀ {messages : List Message} {queue : Q} {endpoint : T},
          ChannelProjection (Event.mk .send message).toCfsm.channel before messages →
          Projects Tree.observes message.receiver before queue endpoint → endpoint.DistinctLabels →
          ∃ updatedType, Projects Tree.observes message.receiver after queue updatedType ∧
            HalfSub Tree.observes Tree.observes (receiverEdit subsort message messages endpoint) updatedType ∧
            updatedType.DistinctLabels)
      (motive_2 := fun event canDiscard before after _ => ∀ {message}, event = ⟨.send, message⟩ →
        ∀ {messages : List Message} {queue : Q} {menu : List Alt},
          AlternativesProjection (Event.mk .send message).toCfsm.channel before messages →
          MenuMatches (fun next state => Projects Tree.observes message.receiver next queue state) menu before →
          (∀ alt ∈ menu, Tree.DistinctLabels alt.next) →
          RetainedProjections message.receiver queue menu after canDiscard (receiverEdit subsort message messages))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
    · intro _ _ _ _ _ _ _ _ selected payload _ equal _ _ _ fifo projected valid
      cases equal
      cases fifo with
      | ready empty _ _ =>
        obtain rfl := empty rfl
        obtain ⟨updated, next, below, deterministic⟩ := projected.send_head_receiver_edit selected payload
        exact ⟨updated, next, below, deterministic valid⟩
    · intro _ _ _ impossible
      cases impossible
    · intro _ _ _ _ ih _ equal _ _ _ fifo projected valid
      cases equal
      cases fifo with
      | mu source =>
        exact ih rfl (initial_unfold source ▸ initial_projects_channel _ source.unfold) projected.unfold valid
    · intro _ _ _ _ _ _ _ channel different _ ih _ equal _ _ _ fifo projected valid
      cases equal
      cases fifo with
      | ready _ first tail =>
        exact receiver_ready_edit (canDiscard := false)
          (fun same => different (congrArg Cfsm.Channel.sender same)) (fun _ => rfl)
          projected valid (ih rfl (.cons first tail))
    · intro _ _ _ _ _ _ _ _ sent _ same different _ ih _ equal _ _ _ fifo projected valid
      cases equal
      cases fifo with
      | ready _ first tail =>
        exact receiver_ready_edit (canDiscard := true)
          (fun same => different (congrArg Cfsm.Channel.receiver same)) (fun receiver => (sent.distinct (same.trans receiver.symm)).elim)
          projected valid (ih rfl (.cons first tail))
    · intro _ _ _ _ _ _ _ _ ih _ equal _ _ _ fifo projected valid
      cases equal
      cases fifo with
      | pending selected continues =>
        cases selected
        exact projected.send_under_pending_receiver_edit valid (ih rfl continues)
    · intro _ _ _ equal _ _ _ _ paired _
      cases paired
      exact .nil
    · intro _ _ _ _ _ _ _ _ _ _ ihFirst ihRest _ equal _ _ _ fifo paired valid
      cases fifo with
      | cons first tail =>
        cases paired with
        | cons child children =>
          obtain ⟨updated, projects, compared, newValid⟩ := ihFirst equal first child (valid _ List.mem_cons_self)
          exact RetainedProjections.keep projects newValid compared (ihRest equal tail children
            (fun alt present => valid alt (List.mem_cons_of_mem _ present)))
    · intro _ _ _ _ _ _ _ ih _ equal _ _ _ fifo paired valid
      cases fifo with
      | cons _ tail =>
        cases paired with
        | cons _ children =>
          exact RetainedProjections.discard (ih equal tail children
            (fun alt present => valid alt (List.mem_cons_of_mem _ present)))
  exact preserve moved rfl fifo projected valid

/-- A receiver remains associated once the projection of the residual
lies above the original projection with the newly queued receive edited. -/
theorem RoleAssociated.send_receiver_of_edit
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {messages : List (Label × List SortName)}
    (associated : RoleAssociated subsort observe Tree.observes global before message.receiver)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (update : ∀ {queue endpoint}, Projects Tree.observes message.receiver global queue endpoint →
      ∃ updated, Projects Tree.observes message.receiver residual queue updated ∧
        HalfSub Tree.observes Tree.observes
          (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
            (some messages.length)) updated) :
    RoleAssociated subsort observe Tree.observes residual after message.receiver := by
  obtain ⟨entry, queue, endpoint, present, projection, queues, typed⟩ := associated
  obtain ⟨updated, projectedAfter, below⟩ := update projection
  have different : message.receiver ≠ message.sender := Ne.symm message.distinct
  have sameType := moved.unchanged message.receiver different
  have unchangedQueue : QueueCongruent (after.queues message.receiver) (before.queues message.receiver) := by
    simpa [Event.toCfsm, different] using moved.send_queues_congr rfl message.receiver
  cases entryAfter : after message.receiver with
  | none =>
    have sameDomain := moved.same_domain subsort observe message.receiver
    simp [entryAfter, present] at sameDomain
  | some final =>
    have equals : final.2 = entry.2 := by
      simpa [TypingContext.endpoint, entryAfter, present] using sameType
    have congruent : QueueCongruent final.1 entry.1 := by
      simpa [TypingContext.queues, entryAfter, present] using unchangedQueue
    have narrowed := Tree.editReceiveAt_supertype subsort reflexive message.sender
      (queuedReceivePayload subsort message.label message.payloads)
      (Local.Async.queuedReceivePayload_subsort subsort reflexive message.label message.payloads)
      (some messages.length) endpoint
    have remainsTyped := (typed.transport_right subsort Tree.observes_functional transitive narrowed).transport_right
      subsort Tree.observes_functional transitive (Local.Async.SyncSubSubsort.of_sync subsort reflexive below.sync)
    exact ⟨final, queue, updated, entryAfter, projectedAfter, queues.congr subsort congruent .refl,
      equals.symm ▸ remainsTyped⟩

omit [DecidableEq Label] in
/-- A nonempty projected FIFO witnesses a pending receive for its receiver. -/
private theorem queued_receiver_participates {channel : Cfsm.Channel n} {global : R} {messages : List Message}
    (fifo : ChannelProjection channel global messages) (nonempty : messages ≠ []) :
    Participates channel.receiver global := by
  refine ChannelProjection.rec
    (motive_1 := fun global messages _ => messages ≠ [] → Participates channel.receiver global)
    (motive_2 := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ fifo nonempty
  · intro no
    exact (no rfl).elim
  · intro _ no
    exact (no rfl).elim
  · intro _ no
    exact (no rfl).elim
  · intro _ _ _ _ _ _ _ _ _ first _ nonempty
    exact .underReady .here (first nonempty)
  · intro _ _ _ _ _ _ _ _ _ other selected _ ih nonempty
    by_cases same : channel = fifoChannel other
    · exact .pending (congrArg Cfsm.Channel.receiver same)
    · exact .underPending selected (ih (by simpa [prependMessage, same] using nonempty))
  · intros
    trivial
  · intros
    trivial

/-- Matched sends preserve association for their receiver, including sends
anticipated across unresolved choices and pending messages. -/
theorem AssociatedContext.send_preserves_receiver
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {global residual : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n Message}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ global residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    RoleAssociated subsort observe Tree.observes residual after message.receiver ∧
      hasParticipant message.receiver residual = true := by
  let event := (Event.mk .send message).toCfsm
  obtain ⟨queuesAfter, queued, projectedAfter⟩ := step_projects_queues globalStep fifo
  have sent : queuesAfter event.channel = queues event.channel ++ [event.message] := queued.1
  have active := hasActingParticipant_of_participates
    (queued_receiver_participates (projectedAfter event.channel) (by rw [sent]; simp))
  have present : hasParticipant message.receiver residual = true := by
    rw [hasParticipant_split]
    exact Bool.or_eq_true_iff.mpr (.inl active)
  have wasPresent : hasParticipant message.receiver global = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    cases (globalStep.preserves_absent _ absent).symm.trans present
  refine ⟨(associated.associated message.receiver wasPresent).send_receiver_of_edit reflexive transitive moved
    (messages := queues event.channel) ?_, present⟩
  intro queue endpoint projected
  obtain ⟨updated, next, below, _⟩ := projected.send_receiver_edit
    (projected.distinct_labels (ListRelated.refl reflexive) distinct balanced) globalStep (fifo event.channel)
  exact ⟨updated, next, below⟩

end Mpst.Scoped.Async.Association
