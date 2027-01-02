import Mpst.Process.Async.VarianceExecution
import Mpst.Scoped.Async.Association.Variance.Scoped
import Mpst.Scoped.Async.Association.Configuration

namespace Mpst.Process.Async

open Scoped.Async.Association
open Scoped.Local (Alternative Observe)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}
variable {subsort : SortName → SortName → Prop}

local notation "Runtime" => Scoped.Async.State (Fin n) Label SortName 0
local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "LocalType" => Scoped.Async.Endpoint n Label SortName
local notation "Observer" => (Scoped.Local.observes : Observe (Fin n) Label SortName LocalType)
local notation "ProcEvent" => Event n Label Value
local notation "TypeEvent" => Scoped.Async.FifoEvent n Label SortName

variable [DecidableEq Label]

/-- A validated process network implements local specifications related
to the global projections by payload-variant asynchronous subtyping. -/
structure TopDownTypedWith (subsort : SortName → SortName → Prop)
    (network : Network) (types : Types) (global : Runtime) : Prop where
  implements : network.Implements types
  associated : AssociatedContext subsort Observer Scoped.Local.Async.Tree.observes global
    (TypingContext.ofConfiguration types)
  valid : (TypingContext.ofConfiguration types).Valid Observer
  distinct : global.distinctLabels
  balanced : BalancedWith (PayloadSubsort subsort) global
  queues : ∃ fifos, Scoped.Async.QueueProjection global fifos

/-- A concrete step is matched by the local accepting signature and a
comparable global event, preserving the entire top-down typing invariant. -/
theorem TopDownTypedWith.subject_reduction (reflexive : ∀ sort, subsort sort sort)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {cast : PayloadCast subsort Value} {before after : Network} {types : Types} {global : Runtime} {event : ProcEvent}
    (typed : TopDownTypedWith subsort before types global)
    (moved : Configuration.stepWith cast event before after) :
    ∃ residual : Types, ∃ target : Runtime, ∃ action globalEvent : TypeEvent,
      ContextStep subsort Observer action (TypingContext.ofConfiguration types) (TypingContext.ofConfiguration residual) ∧
      eraseEventPayloads action = event.erasePayloads ∧
      SignatureFits subsort event.direction event.message.sorts action.message.2 ∧
      GlobalFifoStep subsort globalEvent global target ∧ EventSubtype subsort action globalEvent ∧
      TopDownTypedWith subsort after residual target := by
  obtain ⟨residual, action, typeStep, implements, direction, channel, label, fits⟩ :=
    Configuration.stepWith_preservation moved typed.implements
  obtain ⟨fifos, projection⟩ := typed.queues
  obtain ⟨globalEvent, target, matched, compared, associated⟩ := typed.associated.complete reflexive transitive
    Scoped.Local.observes_functional (fun _ valid => valid.progress) (fun present => (typed.valid.2 present).1)
    typeStep typed.distinct typed.balanced projection
  have same : eraseEventPayloads action = event.erasePayloads := by
    simp [eraseEventPayloads, Event.erasePayloads, Event.erase, eraseMessagePayload, Message.erase, direction, channel, label]
  have globalStep : GlobalFifoStep subsort globalEvent.toCfsm global target := by
    simpa only [GlobalFifoStep, Scoped.Async.Event.ofCfsm_toCfsm] using matched
  obtain ⟨_, _, afterQueues⟩ := step_projects_queues matched projection
  exact ⟨residual, target, action, globalEvent.toCfsm, typeStep, same, fits, globalStep, compared,
    implements, associated, typeStep.valid_ofConfiguration Scoped.Local.observes_functional typed.valid,
    matched.preserves_distinctLabels typed.distinct, BalancedWith.step typed.balanced matched, ⟨_, afterQueues⟩⟩

/-- If the associated global state can progress, the process network can
make a communication that is matched by a global transition. -/
theorem TopDownTypedWith.session_fidelity (reflexive : ∀ sort, subsort sort sort)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c) (cast : PayloadCast subsort Value)
    {network : Network} {types : Types} {global proposedResidual : Runtime} {proposed : TypeEvent}
    (typed : TopDownTypedWith subsort network types global)
    (proposedStep : GlobalFifoStep subsort proposed global proposedResidual) :
    ∃ event : ProcEvent, ∃ after residual target, ∃ action globalEvent : TypeEvent,
      Configuration.stepWith cast event network after ∧
      ContextStep subsort Observer action (TypingContext.ofConfiguration types) (TypingContext.ofConfiguration residual) ∧
      eraseEventPayloads action = event.erasePayloads ∧
      SignatureFits subsort event.direction event.message.sorts action.message.2 ∧
      GlobalFifoStep subsort globalEvent global target ∧ EventSubtype subsort action globalEvent ∧
      TopDownTypedWith subsort after residual target := by
  have progress (source : LocalType) (holds : (Observe.Validated Observer) source) :
      ∃ head, Observer source head ∧ ∀ alt ∈ head.alternatives, (Observe.Validated Observer) alt.next := by
    obtain ⟨head, seen, _, children⟩ := holds.progress
    exact ⟨head, seen, children⟩
  obtain ⟨_, projection⟩ := typed.queues
  obtain ⟨_, _, enabled⟩ := typed.associated.has_step reflexive transitive Scoped.Local.observes_functional
    progress (fun present => (typed.valid.2 present).1) proposedStep typed.balanced projection
  obtain ⟨event, after, moved, _⟩ := Configuration.canServeWith cast typed.implements enabled
  obtain ⟨residual, target, action, globalEvent, typeStep, same, fits, matched, compared, preserved⟩ :=
    typed.subject_reduction reflexive transitive moved
  exact ⟨event, after, residual, target, action, globalEvent, moved, typeStep, same, fits, matched, compared, preserved⟩

/-- The top-down typing invariant guarantees fair liveness of the process
network, using the general theorem for asynchronously associated contexts. -/
theorem TopDownTypedWith.process_live (reflexive : ∀ sort, subsort sort sort)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c) (cast : PayloadCast subsort Value)
    {network : Network} {types : Types} {global : Runtime} (typed : TopDownTypedWith subsort network types global) :
    ProcessLiveWith cast network := by
  obtain ⟨_, projection⟩ := typed.queues
  obtain ⟨safe, _, live⟩ := typed.associated.properties reflexive transitive Scoped.Local.observes_functional typed.valid
    typed.distinct typed.balanced projection
  exact live.processLiveWith cast (fun _ valid => valid.progress) (fun role => (typed.valid.2 (TypingContext.ofConfiguration_endpoint types role)).1)
    safe typed.implements

/-- Executable projections and asynchronous subtype witnesses initialise the
validated top-down process typing invariant. -/
theorem TopDownTypedWith.initial_of_projections [DecidableEq SortName]
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {programs : Programs n Label Value} {protocol : Scoped.Global (Fin n) Label SortName 0}
    {candidate expected : Scoped.Async.Endpoints n Label SortName}
    (wellFormed : RuntimeWellFormedWith (PayloadSubsort subsort) (Scoped.Async.initial protocol))
    (projected : ∀ role, Scoped.Global.projectFull role protocol = some (expected role))
    (subtypes : ∀ role, Scoped.Local.Async.AsyncSubSubsort subsort Observer Observer (candidate role) (expected role))
    (validCandidate : ∀ role, (candidate role).guarded ∧ (candidate role).distinctLabels ∧ Scoped.Global.peersDistinct role (candidate role))
    (typed : ∀ role, Typed (programs role) (candidate role)) :
    TopDownTypedWith subsort (Configuration.initial programs) (Scoped.Async.Configuration.initial candidate) (Scoped.Async.initial protocol) := by
  have associated := initial_projection_subtypes_associated reflexive transitive projected subtypes
    (fun role => ⟨(validCandidate role).1, (validCandidate role).2.1⟩)
  refine ⟨Configuration.initial_implements typed, (TypingContext.ofConfiguration_initial candidate).symm ▸ associated,
    ⟨SenderQueues.ofFifos_valid _, ?_⟩, wellFormed.distinct, wellFormed.balanced.1,
    ⟨_, Scoped.Async.initial_projects_queues protocol⟩⟩
  intro role endpoint present
  obtain rfl := Option.some.inj present.symm
  exact scoped_validated (validCandidate role).1 (validCandidate role).2.1 (validCandidate role).2.2

/-- Executable projections give live processes even when their local
optimisations narrow outputs or widen input payloads. -/
theorem initial_process_live_of_projectionsWith [DecidableEq SortName]
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (cast : PayloadCast subsort Value) {programs : Programs n Label Value}
    {protocol : Scoped.Global (Fin n) Label SortName 0} {candidate expected : Scoped.Async.Endpoints n Label SortName}
    (wellFormed : RuntimeWellFormedWith (PayloadSubsort subsort) (Scoped.Async.initial protocol))
    (projected : ∀ role, Scoped.Global.projectFull role protocol = some (expected role))
    (subtypes : ∀ role, Scoped.Local.Async.AsyncSubSubsort subsort Observer Observer (candidate role) (expected role))
    (validCandidate : ∀ role, (candidate role).guarded ∧ (candidate role).distinctLabels ∧ Scoped.Global.peersDistinct role (candidate role))
    (typed : ∀ role, Typed (programs role) (candidate role)) : ProcessLiveWith cast (Configuration.initial programs) :=
  (TopDownTypedWith.initial_of_projections reflexive transitive wellFormed projected subtypes validCandidate typed).process_live
    reflexive transitive cast

end Mpst.Process.Async
