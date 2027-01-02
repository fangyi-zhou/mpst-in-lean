import Mpst.Scoped.Async.Association.Queues.Congruence
import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Async.Association

variable {n : Nat} {Label SortName Endpoint : Type}

abbrev ContextEntry (n : Nat) (Label SortName Endpoint : Type) :=
  List (Fin n × (Label × List SortName)) × Endpoint

/-- A typing context is a partial map from roles to sender queues and endpoints. -/
abbrev TypingContext (n : Nat) (Label SortName Endpoint : Type) :=
  Fin n → Option (ContextEntry n Label SortName Endpoint)

namespace TypingContext

variable (context : TypingContext n Label SortName Endpoint)

/-- The queue of an omitted role is empty. -/
def queues : SenderQueues n (Label × List SortName) :=
  fun role => ((context role).map Prod.fst).getD []

def endpoint (role : Fin n) : Option Endpoint := (context role).map Prod.snd

def ofConfiguration (configuration : Configuration n Label SortName Endpoint) :
    TypingContext n Label SortName Endpoint :=
  fun role => some (SenderQueues.ofFifos configuration.queues role, configuration.endpoints role)

@[simp] theorem ofConfiguration_queues (configuration : Configuration n Label SortName Endpoint) :
    (ofConfiguration configuration).queues = SenderQueues.ofFifos configuration.queues := rfl

@[simp] theorem ofConfiguration_endpoint (configuration : Configuration n Label SortName Endpoint) (role : Fin n) :
    (ofConfiguration configuration).endpoint role = some (configuration.endpoints role) := rfl

end TypingContext

variable (subsort : SortName → SortName → Prop)
variable (observe : Local.Observe (Fin n) Label SortName Endpoint)

/-- Context transitions from Definition 9, modulo sender-queue congruence.
The event of a receive names the accepting endpoint's payload sorts. The
FIFO step removes the queued sorts, which must subsort the accepted sorts. -/
structure ContextStep (event : FifoEvent n Label SortName)
    (before after : TypingContext n Label SortName Endpoint) : Prop where
  endpoints : ∃ source next,
    before.endpoint event.subject = some source ∧ after.endpoint event.subject = some next ∧
    Local.ObservedStep observe event.direction (Async.peer event) event.message.1 event.message.2 source next
  unchanged : ∀ role, role ≠ event.subject → after.endpoint role = before.endpoint role
  queued : ∃ payloads,
    (match event.direction with
     | .send => payloads = event.message.2
     | .receive => (before event.channel.sender).isSome ∧ PayloadSubsort subsort payloads event.message.2) ∧
    SenderQueues.step { event with message := (event.message.1, payloads) } before.queues after.queues

theorem ContextStep.same_domain {event : FifoEvent n Label SortName}
    {before after : TypingContext n Label SortName Endpoint}
    (moved : ContextStep subsort observe event before after) (role : Fin n) :
    (before role).isSome = (after role).isSome := by
  by_cases active : role = event.subject
  · subst role
    obtain ⟨source, next, first, last, _⟩ := moved.endpoints
    have present : (before.endpoint event.subject).isSome = (after.endpoint event.subject).isSome := by
      simp [first, last]
    simpa [TypingContext.endpoint] using present
  · have present := congrArg Option.isSome (moved.unchanged role active).symm
    simpa [TypingContext.endpoint] using present

theorem ContextStep.receive_fifo {event : FifoEvent n Label SortName}
    {before after : TypingContext n Label SortName Endpoint}
    (moved : ContextStep subsort observe event before after) (receiving : event.direction = .receive) :
    ∃ payloads, (before event.channel.sender).isSome ∧ PayloadSubsort subsort payloads event.message.2 ∧
      before.queues.fifos event.channel = (event.message.1, payloads) :: after.queues.fifos event.channel := by
  obtain ⟨payloads, compared, movedQueues⟩ := moved.queued
  rw [receiving] at compared
  refine ⟨payloads, compared.1, compared.2, ?_⟩
  have on := (SenderQueues.step_to_fifos (event := { event with message := (event.message.1, payloads) }) movedQueues).1
  simpa [receiving] using on

section

variable {subsort observe}

/-- Forget label uniqueness when only observation and closure are needed. -/
theorem progress_of_distinct_labels {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Local.Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (source : Endpoint) (holds : valid source) :
    ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
  obtain ⟨head, seen, _, children⟩ := progress source holds
  exact ⟨head, seen, children⟩

theorem ContextStep.valid_endpoints
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      ∀ alt ∈ head.alternatives, valid alt.next)
    {event : FifoEvent n Label SortName} {before after : TypingContext n Label SortName Endpoint}
    (moved : ContextStep subsort observe event before after)
    (initial : ∀ {role source}, before.endpoint role = some source → valid source) :
    ∀ {role next}, after.endpoint role = some next → valid next := by
  intro role next present
  by_cases receives : role = event.subject
  · subst role
    obtain ⟨source, final, first, last, head, observed, step⟩ := moved.endpoints
    have same := Option.some.inj (last.symm.trans present)
    subst next
    obtain ⟨oldHead, visible, children⟩ := progress source (initial first)
    obtain rfl := functional visible observed
    cases step with
    | choose member => exact children _ member
  · exact initial ((moved.unchanged role receives).symm.trans present)

/-- Deterministic labels make an event determine the endpoint update. -/
theorem ContextStep.equal_endpoints_after
    (functional : observe.Functional)
    {before after reference next : TypingContext n Label SortName Endpoint} {event : FifoEvent n Label SortName}
    (same : before.endpoint = reference.endpoint)
    (unique : ∀ {source head}, before.endpoint event.subject = some source → observe source head →
      (head.alternatives.map Local.Alternative.label).Nodup)
    (left : ContextStep subsort observe event before after) (right : ContextStep subsort observe event reference next) :
    after.endpoint = next.endpoint := by
  funext role
  by_cases acts : role = event.subject
  · subst role
    obtain ⟨source, target, first, last, head, seen, chosen⟩ := left.endpoints
    obtain ⟨otherSource, otherTarget, otherFirst, otherLast, otherHead, otherSeen, otherChosen⟩ := right.endpoints
    rw [← same] at otherFirst
    obtain rfl := Option.some.inj (first.symm.trans otherFirst)
    rw [functional otherSeen seen] at otherChosen
    have sameNext := chosen.deterministic (unique first seen) otherChosen
    rw [last, otherLast, sameNext]
  · rw [left.unchanged role acts, right.unchanged role acts, same]

theorem ContextStep.send_queues_congr {event : FifoEvent n Label SortName}
    {before after : TypingContext n Label SortName Endpoint}
    (moved : ContextStep subsort observe event before after) (sending : event.direction = .send) (role : Fin n) :
    QueueCongruent (after.queues role)
      (if role = event.channel.sender then before.queues role ++ [(event.channel.receiver, event.message)]
        else before.queues role) := by
  obtain ⟨actual, equals, sends⟩ := moved.queued
  rw [sending] at equals
  subst actual
  cases event
  exact SenderQueues.send_append sends sending role


private theorem ContextStep.of_queue_update {event : FifoEvent n Label SortName}
    {before : TypingContext n Label SortName Endpoint} {source next : Endpoint}
    (present : before.endpoint event.subject = some source)
    (action : Local.ObservedStep observe event.direction (Async.peer event) event.message.1 event.message.2 source next)
    (senderPresent : (before event.channel.sender).isSome) (actual : List SortName)
    (comparison : match event.direction with
      | .send => actual = event.message.2
      | .receive => (before event.channel.sender).isSome ∧ PayloadSubsort subsort actual event.message.2)
    (queues : SenderQueues n (Label × List SortName))
    (queued : SenderQueues.step {event with message := (event.message.1, actual)} before.queues queues)
    (otherQueues : ∀ role, role ≠ event.channel.sender → queues role = before.queues role) :
    ∃ after, ContextStep subsort observe event before after := by
  let after : TypingContext n Label SortName Endpoint := fun role =>
    (before role).map fun entry => (queues role, if role = event.subject then next else entry.2)
  have nextPresent : after.endpoint event.subject = some next := by
    cases entry : before event.subject with
    | none => simp [TypingContext.endpoint, entry] at present
    | some current => simp [after, TypingContext.endpoint, entry]
  have afterQueues : after.queues = queues := by
    funext role
    cases entry : before role with
    | none =>
      have away : role ≠ event.channel.sender := by
        intro same
        simp [← same, entry] at senderPresent
      rw [otherQueues role away]
      simp [after, TypingContext.queues, entry]
    | some _ => simp [after, TypingContext.queues, entry]
  refine ⟨after, ⟨source, next, present, nextPresent, action⟩, ?_, ⟨actual, comparison, afterQueues.symm ▸ queued⟩⟩
  intro role other
  cases entry : before role <;> simp [after, TypingContext.endpoint, entry, other]

/-- An exposed local output is enabled. The context appends the message
and advances the sending endpoint. -/
theorem ContextStep.send_of_endpoint {before : TypingContext n Label SortName Endpoint}
    {channel : Cfsm.Channel n} {source next : Endpoint} {label : Label} {sorts : List SortName}
    (present : before.endpoint channel.sender = some source)
    (action : Local.ObservedStep observe .send channel.receiver label sorts source next) :
    ∃ after, ContextStep subsort observe ⟨.send, channel, label, sorts⟩ before after := by
  let event : FifoEvent n Label SortName := ⟨.send, channel, label, sorts⟩
  have senderPresent : (before channel.sender).isSome := by
    simpa [TypingContext.endpoint] using congrArg Option.isSome present
  apply ContextStep.of_queue_update (event := event) present action senderPresent sorts rfl _
    (SenderQueues.send_to_append (event := event) rfl before.queues)
  intro role different
  simp [event, different]

/-- An exposed input is enabled when the oldest queued message for its
channel has the required label and a compatible payload. -/
theorem ContextStep.receive_of_endpoint {before : TypingContext n Label SortName Endpoint}
    {channel : Cfsm.Channel n} {source next : Endpoint} {label : Label} {sorts actual : List SortName}
    (present : before.endpoint channel.receiver = some source)
    (action : Local.ObservedStep observe .receive channel.sender label sorts source next)
    (senderPresent : (before channel.sender).isSome) (accepted : PayloadSubsort subsort actual sorts)
    {rest : List (Label × List SortName)}
    (available : before.queues.fifos channel = (label, actual) :: rest) :
    ∃ after, ContextStep subsort observe ⟨.receive, channel, label, sorts⟩ before after := by
  let event : FifoEvent n Label SortName := ⟨.receive, channel, label, sorts⟩
  let queuedEvent : FifoEvent n Label SortName := ⟨.receive, channel, label, actual⟩
  apply ContextStep.of_queue_update (event := event) present action senderPresent actual ⟨senderPresent, accepted⟩ _
    (SenderQueues.receive_to_dequeue (event := queuedEvent) rfl available)
  intro role different
  change role ≠ channel.sender at different
  simp [queuedEvent, different]

end

/-- With equality payloads, the context's event identifies the
message used by its FIFO step. -/
theorem ContextStep.fifo_step_eq {event : FifoEvent n Label SortName}
    {before after : TypingContext n Label SortName Endpoint}
    (moved : ContextStep Eq observe event before after) :
    Cfsm.QueueStep event before.queues.fifos after.queues.fifos := by
  obtain ⟨payloads, comparison, queue⟩ := moved.queued
  have same : payloads = event.message.2 := by
    cases direction : event.direction with
    | send => simpa only [direction] using comparison
    | receive =>
      rw [direction] at comparison
      exact ListRelated.eq_iff.mp comparison.2
  have rebuilt : { event with message := (event.message.1, payloads) } = event := by
    cases event
    cases same
    rfl
  exact SenderQueues.step_to_fifos (rebuilt ▸ queue)

/-- On total scoped contexts and equality payloads, the journal transitions
coincide with the existing asynchronous configuration transitions. -/
theorem contextStep_ofConfiguration_with_iff
    {observe : Local.Observe (Fin n) Label SortName Endpoint}
    {transition : EndpointTransition n Label SortName Endpoint}
    (steps : ∀ {direction other label sorts start finish},
      Local.ObservedStep observe direction other label sorts start finish ↔ transition direction other label sorts start finish)
    {event : FifoEvent n Label SortName}
    {before after : Configuration n Label SortName Endpoint} :
    ContextStep Eq observe event (TypingContext.ofConfiguration before) (TypingContext.ofConfiguration after)
      ↔ Configuration.stepWith transition event before after := by
  have queues := SenderQueues.step_iff_fifo_step event (SenderQueues.ofFifos_valid before.queues)
    (SenderQueues.ofFifos_valid after.queues)
  rw [SenderQueues.fifos_ofFifos, SenderQueues.fifos_ofFifos] at queues
  constructor
  · intro moved
    obtain ⟨source, next, first, last, step⟩ := moved.endpoints
    simp only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] at first last
    subst source
    subst next
    refine ⟨steps.mp step, ?_, ?_⟩
    · intro role different
      simpa only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] using moved.unchanged role different
    · simpa only [TypingContext.ofConfiguration_queues, SenderQueues.fifos_ofFifos] using moved.fifo_step_eq
  · rintro ⟨step, same, fifo⟩
    refine ⟨⟨_, _, rfl, rfl, steps.mpr step⟩, ?_, ?_⟩
    · intro role different
      simpa only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] using same role different
    · refine ⟨event.message.2, ?_, ?_⟩
      · cases direction : event.direction with
        | send => rfl
        | receive => exact ⟨rfl, ListRelated.refl (fun _ => rfl) _⟩
      · have rebuilt : { event with message := (event.message.1, event.message.2) } = event := by cases event; rfl
        exact rebuilt.symm ▸ queues.mpr fifo

theorem contextStep_ofConfiguration_iff {event : FifoEvent n Label SortName}
    {before after : Configuration n Label SortName} :
    ContextStep Eq Local.observes event (TypingContext.ofConfiguration before) (TypingContext.ofConfiguration after)
      ↔ Configuration.step event before after :=
  contextStep_ofConfiguration_with_iff Local.observes_step_iff

end Mpst.Scoped.Async.Association
