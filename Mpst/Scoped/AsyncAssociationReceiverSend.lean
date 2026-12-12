import Mpst.Scoped.AsyncAssociationReceivePayload
import Mpst.Scoped.AsyncAssociation
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative HalfSub Head Observe)
open Local.Async (Tree queuedReceivePayload queuedReceivePayload_matched receiveIndexAfter receivePayloadAt)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))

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
        (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads) (some 0)) updated := by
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
        HalfSub.of_heads edited (Tree.head_graft head) (.receive ?_)⟩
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
    (childUpdate : ∀ {tail original}, Projects Tree.observes message.receiver first tail original →
      ∃ updated, Projects Tree.observes message.receiver next tail updated ∧
        HalfSub Tree.observes Tree.observes
          (original.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
            (some messages.length)) updated) :
    ∃ updated, Projects Tree.observes message.receiver (.branch (.pending channel 0) label sorts next .nil) queue updated ∧
      HalfSub Tree.observes Tree.observes
        (endpoint.editReceiveAt message.sender (queuedReceivePayload subsort message.label message.payloads)
          (some (prependMessage (Event.mk .send message).toCfsm.channel (fifoChannel channel) (label, sorts) messages).length))
        updated := by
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
    obtain ⟨updated, continues, below⟩ := childUpdate child
    refine ⟨updated, .of_head ?_ ?_ .branch (.pendingSender sender queued continues), ?_⟩
    · intro inactive
      rw [hasActingParticipant_pending] at inactive
      exact continues.heads.1 (Bool.or_eq_false_iff.mp inactive).2
    · intro impossible
      simp [hasQueuedSender_pending, sender] at impossible
    · change HalfSub Tree.observes Tree.observes (endpoint.editReceiveAt message.sender edit index) _
      simpa only [index, prependMessage, ite_eq_right different] using below
  | pendingReceiver receiver seen child =>
    rename_i original
    obtain ⟨updated, continues, below⟩ := childUpdate child
    let head : Head (Fin n) Label SortName T := .choice .receive channel.sender ⟨label, sorts, updated⟩ []
    have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
    have notSender : message.receiver ≠ channel.sender := fun sender => channel.distinct (sender.symm.trans receiver)
    obtain ⟨remaining, keptPayload⟩ := pending_receive_index (message := message) receiver label sorts messages
    have edited : Tree.observes (endpoint.editReceiveAt message.sender edit index)
        (.choice .receive channel.sender ⟨label, sorts, original.editReceiveAt message.sender edit (some messages.length)⟩ []) := by
      simpa only [index, tracked, keptPayload, remaining, List.map_nil] using
        Tree.editReceiveAt_choice message.sender edit index seen
    refine ⟨Tree.graft head, .of_head ?_ ?_ .branch (.pendingReceiver receiver shown continues),
      HalfSub.of_heads edited shown (.receive ?_)⟩
    · intro impossible
      simp [hasActingParticipant_pending, receiver] at impossible
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, notSender] using empty)
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨_, List.mem_cons_self, rfl, rfl, below⟩
  | pendingHidden sender receiver child =>
    have different : tracked ≠ fifoChannel channel := fun equal => receiver (sameReceiver equal)
    obtain ⟨updated, continues, below⟩ := childUpdate child
    refine ⟨updated, .of_head ?_ ?_ .branch (.pendingHidden sender receiver continues), ?_⟩
    · intro inactive
      exact continues.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact continues.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
    · change HalfSub Tree.observes Tree.observes (endpoint.editReceiveAt message.sender edit index) _
      simpa only [index, prependMessage, ite_eq_right different] using below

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

end Mpst.Scoped.Async.Association
