import Mpst.Scoped.AsyncAssociationContext
import Mpst.Scoped.AsyncAssociationLocalSubtyping
import Mpst.Scoped.AsyncAssociationProjection
import Mpst.Scoped.Validation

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

/-- The association printed in Definition 21. Each role of the global type
has an entry that refines a projection of that role. -/
def Associated (global : Runtime) (context : Context) : Prop :=
  ∀ role, hasParticipant role global = true →
    ∃ current : ContextEntry n Label SortName Endpoint, ∃ queue projected,
      context role = some current ∧
      Projects projectionObserve role global queue projected ∧
      SenderQueueSubtype subsort current.1 queue ∧
      AsyncSubSubsort subsort observe projectionObserve current.2 projected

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

/-- The printed association is vacuous at a terminated global type. -/
theorem associated_end (context : Context) : Associated subsort observe projectionObserve .end context := by
  intro role present
  cases present

end Mpst.Scoped.Async.Association
