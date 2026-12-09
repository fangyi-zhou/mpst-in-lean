import Mpst.Scoped.AsyncAssociationQueues
import Mpst.Scoped.HalfSubtyping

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

def ofConfiguration (configuration : Configuration n Label SortName) :
    TypingContext n Label SortName (Async.Endpoint n Label SortName) :=
  fun role => some (SenderQueues.ofFifos configuration.queues role, configuration.endpoints role)

@[simp] theorem ofConfiguration_queues (configuration : Configuration n Label SortName) :
    (ofConfiguration configuration).queues = SenderQueues.ofFifos configuration.queues := rfl

@[simp] theorem ofConfiguration_endpoint (configuration : Configuration n Label SortName) (role : Fin n) :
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

end

/-- On total scoped contexts and equality payloads, the journal transitions
coincide with the existing asynchronous configuration transitions. -/
theorem contextStep_ofConfiguration_iff {event : FifoEvent n Label SortName}
    {before after : Configuration n Label SortName} :
    ContextStep Eq Local.observes event (TypingContext.ofConfiguration before) (TypingContext.ofConfiguration after)
      ↔ Configuration.step event before after := by
  have queues := SenderQueues.step_iff_fifo_step event (SenderQueues.ofFifos_valid before.queues)
    (SenderQueues.ofFifos_valid after.queues)
  rw [SenderQueues.fifos_ofFifos, SenderQueues.fifos_ofFifos] at queues
  constructor
  · intro moved
    obtain ⟨source, next, first, last, step⟩ := moved.endpoints
    simp only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] at first last
    subst source
    subst next
    refine ⟨Local.observes_step_iff.mp step, ?_, ?_⟩
    · intro role different
      simpa only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] using moved.unchanged role different
    · obtain ⟨payloads, comparison, fifo⟩ := moved.queued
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
      exact queues.mp (rebuilt ▸ fifo)
  · rintro ⟨step, same, fifo⟩
    refine ⟨⟨_, _, rfl, rfl, Local.observes_step_iff.mpr step⟩, ?_, ?_⟩
    · intro role different
      simpa only [TypingContext.ofConfiguration_endpoint, Option.some.injEq] using same role different
    · refine ⟨event.message.2, ?_, ?_⟩
      · cases direction : event.direction with
        | send => rfl
        | receive => exact ⟨rfl, ListRelated.refl (fun _ => rfl) _⟩
      · have rebuilt : { event with message := (event.message.1, event.message.2) } = event := by cases event; rfl
        exact rebuilt.symm ▸ queues.mpr fifo

end Mpst.Scoped.Async.Association
