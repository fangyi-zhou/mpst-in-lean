import Mpst.Scoped.Async.Association.Context.Syntax
import Mpst.Scoped.Async.Association.Variance.LocalSubtyping
import Mpst.Scoped.Async.Association.Projection.Definition
import Mpst.Scoped.Syntax.Validation

namespace Mpst.Scoped.Async.Association

open Local (Observe)
open Local.Async (AsyncSubSubsort)

variable {n : Nat} {Label SortName Endpoint Projected : Type} [DecidableEq Label]

local notation "Runtime" => State (Fin n) Label SortName 0
local notation "Context" => TypingContext n Label SortName Endpoint

/-- The scoped runtime conditions used by association: guarded recursion,
distinct branch labels, and the journal's balancedness and queue counts. -/
structure RuntimeWellFormedWith (accepts : List SortName → List SortName → Prop)
    (global : Runtime) : Prop where
  guarded : global.guarded = true
  distinct : global.distinctLabels = true
  balanced : BalancedPlusWith accepts global

abbrev RuntimeWellFormed : Runtime → Prop := RuntimeWellFormedWith Eq

variable (subsort : SortName → SortName → Prop)
variable (observe : Observe (Fin n) Label SortName Endpoint)
variable (projectionObserve : Observe (Fin n) Label SortName Projected)

/-- A context entry refines the projected queue and endpoint for one role. -/
def RoleAssociated (global : Runtime) (context : Context) (role : Fin n) : Prop :=
  ∃ current : ContextEntry n Label SortName Endpoint, ∃ queue projected,
    context role = some current ∧
    Projects projectionObserve role global queue projected ∧
    SenderQueueSubtype subsort current.1 queue ∧
    AsyncSubSubsort subsort observe projectionObserve current.2 projected

/-- The association printed in Definition 21. Each role of the global type
has an entry that refines a projection of that role. -/
def Associated (global : Runtime) (context : Context) : Prop :=
  ∀ role, hasParticipant role global = true →
    RoleAssociated subsort observe projectionObserve global context role

theorem Associated.covers {global : Runtime} {context : Context}
    (associated : Associated subsort observe projectionObserve global context)
    {role : Fin n} (present : hasParticipant role global = true) :
    (context role).isSome := by
  obtain ⟨_, _, _, entry, _⟩ := associated role present
  simp [entry]

/-- Entries outside the current global type, if retained in the context,
have empty queues and observe termination. -/
def IdleOutside (global : Runtime) (context : Context) : Prop :=
  ∀ role, hasParticipant role global = false →
    ∀ entry, context role = some entry → entry.1 = [] ∧ observe entry.2 .end

/-- Association in a context whose extra entries are idle. Retaining
terminated entries keeps the context domain stable during reduction. -/
structure AssociatedContext (global : Runtime) (context : Context) : Prop where
  associated : Associated subsort observe projectionObserve global context
  idleOutside : IdleOutside observe global context

omit [DecidableEq Label] in
theorem IdleOutside.subject_participates {global : Runtime} {before after : Context}
    {event : FifoEvent n Label SortName}
    (functional : observe.Functional) (idle : IdleOutside observe global before)
    (moved : ContextStep subsort observe event before after) :
    hasParticipant event.subject global = true := by
  by_cases off : hasParticipant event.subject global = true
  · exact off
  · exfalso
    have absent : hasParticipant event.subject global = false := Bool.eq_false_iff.mpr off
    obtain ⟨source, _, first, _, head, exposed, chosen⟩ := moved.endpoints
    cases entry : before event.subject with
    | none => simp [TypingContext.endpoint, entry] at first
    | some current =>
      have same : current.2 = source := by simpa [TypingContext.endpoint, entry] using first
      have ended := (idle event.subject absent current entry).2
      rw [functional exposed (same ▸ ended)] at chosen
      cases chosen

omit [DecidableEq Label] in
theorem IdleOutside.receive_sender_participates {global : Runtime} {before after : Context}
    {event : FifoEvent n Label SortName}
    (idle : IdleOutside observe global before) (moved : ContextStep subsort observe event before after)
    (receiving : event.direction = .receive) :
    hasParticipant event.channel.sender global = true := by
  obtain ⟨_, present, _, contents⟩ := moved.receive_fifo subsort observe receiving
  cases entry : before event.channel.sender with
  | none => simp [entry] at present
  | some current =>
    by_cases participates : hasParticipant event.channel.sender global = true
    · exact participates
    · have absent := Bool.eq_false_iff.mpr participates
      have empty := (idle event.channel.sender absent current entry).1
      change messagesFor event.channel.receiver (before.queues event.channel.sender) = _ at contents
      simp [TypingContext.queues, entry, empty, messagesFor] at contents

/-- A context receive removes an actual message that has a corresponding
head message in the sender's projection. The actual payload subsorts both
the receive's advertised payload and the projected queue payload. -/
theorem AssociatedContext.receive_projected_queue {global : Runtime} {before after : Context}
    {event : FifoEvent n Label SortName}
    (associated : AssociatedContext subsort observe projectionObserve global before)
    (moved : ContextStep subsort observe event before after) (receiving : event.direction = .receive) :
    ∃ (projected : Projected) (queue : List (Fin n × (Label × List SortName)))
      (actual expected : List SortName) (rest : List (Label × List SortName)),
      Projects projectionObserve event.channel.sender global queue projected ∧
      (before.queues.fifos event.channel = (event.message.1, actual) :: after.queues.fifos event.channel) ∧
      messagesFor event.channel.receiver queue = (event.message.1, expected) :: rest ∧
      PayloadSubsort subsort actual event.message.2 ∧ PayloadSubsort subsort actual expected := by
  have role := IdleOutside.receive_sender_participates subsort observe associated.idleOutside moved receiving
  obtain ⟨current, queue, projected, entry, projection, queueSubtype, _⟩ :=
    associated.associated event.channel.sender role
  obtain ⟨actual, _, accepts, contents⟩ := moved.receive_fifo subsort observe receiving
  have relation := queueSubtype.messagesFor subsort event.channel.receiver
  have actualQueue : before.queues.fifos event.channel = messagesFor event.channel.receiver current.1 := by
    simp [SenderQueues.fifos, TypingContext.queues, entry]
  rw [← actualQueue, contents] at relation
  generalize observed : messagesFor event.channel.receiver queue = messages at relation
  cases relation with
  | @cons _ queued _ rest head _ =>
    obtain ⟨sameLabel, payload⟩ := head
    have message : queued = (event.message.1, queued.2) := Prod.ext sameLabel.symm rfl
    exact ⟨projected, queue, actual, queued.2, rest, projection, contents,
      observed.trans (congrArg (· :: rest) message), accepts, payload⟩

/-- The printed association is vacuous at a terminated global type. -/
theorem associated_end (context : Context) : Associated subsort observe projectionObserve .end context := by
  intro role present
  cases present

end Mpst.Scoped.Async.Association
