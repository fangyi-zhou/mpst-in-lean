import Mpst.Process.AsyncExecution
import Mpst.Scoped.AsyncAssociationConfiguration
import Mpst.Scoped.AsyncAssociationProjectionLiveness

namespace Mpst.Process.Async

open Scoped.Async.Association
open Scoped.Local (Alternative Observe)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type} [DecidableEq Label]

local notation "Runtime" => Scoped.Async.State (Fin n) Label SortName 0
local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "LocalType" => Scoped.Async.Endpoint n Label SortName
local notation "ProcEvent" => Event n Label Value

/-- A scoped process network implements an asynchronously associated
typing context at equality payloads. -/
structure TopDownTyped (valid : LocalType → Prop)
    (network : Network) (types : Types) (global : Runtime) : Prop where
  implements : network.Implements types
  associated : AssociatedContext Eq Scoped.Local.observes Scoped.Local.Async.Tree.observes global
    (TypingContext.ofConfiguration types)
  endpoints : ∀ role, valid (types.endpoints role)
  distinct : global.distinctLabels
  balanced : BalancedWith (PayloadSubsort Eq) global
  queues : ∃ fifos, Scoped.Async.QueueProjection global fifos

omit [DecidableEq Label] in

private theorem eq_of_event_subtype {actual projected : Scoped.Async.FifoEvent n Label SortName}
    (compared : EventSubtype Eq actual projected) : actual = projected := by
  obtain ⟨direction, channel, label, payload⟩ := compared
  cases side : actual.direction with
  | send =>
    have sorts : actual.message.2 = projected.message.2 := ListRelated.eq_iff.mp (by simpa only [side] using payload)
    cases actual
    cases projected
    cases direction
    cases channel
    exact congrArg (Cfsm.Event.mk _ _) (Prod.ext label sorts)
  | receive =>
    have sorts : projected.message.2 = actual.message.2 := ListRelated.eq_iff.mp (by simpa only [side] using payload)
    cases actual
    cases projected
    cases direction
    cases channel
    exact congrArg (Cfsm.Event.mk _ _) (Prod.ext label sorts.symm)

/-- A concrete process step preserves top-down typing and is matched by
the global step carrying exactly its erased event. -/
theorem TopDownTyped.subject_reduction {valid : LocalType → Prop}
    (progress : ∀ source, valid source →
      ∃ head, Scoped.Local.observes source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next)
    {before after : Network} {types : Types} {global : Runtime} {event : ProcEvent}
    (typed : TopDownTyped valid before types global)
    (moved : Configuration.step event before after) :
    ∃ residual target, Scoped.Async.Configuration.step event.erase types residual ∧
      GlobalFifoStep Eq event.erase global target ∧ TopDownTyped valid after residual target := by
  obtain ⟨residual, typeStep, implements⟩ := Configuration.step_preservation moved typed.implements
  let contextStep := contextStep_ofConfiguration_iff.mpr typeStep
  have endpointValid {role : Fin n} {source : LocalType}
      (present : (TypingContext.ofConfiguration types).endpoint role = some source) : valid source :=
    Option.some.inj present ▸ typed.endpoints role
  obtain ⟨fifos, projection⟩ := typed.queues
  obtain ⟨globalEvent, target, matched, compared, associated⟩ := typed.associated.complete
    (fun _ => rfl) (fun first second => first.trans second) Scoped.Local.observes_functional progress
    endpointValid contextStep typed.distinct typed.balanced projection
  have observes (source : LocalType) (holds : valid source) :
      ∃ head, Scoped.Local.observes source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  have exactEvent := eq_of_event_subtype compared
  have globalStep : GlobalFifoStep Eq event.erase global target := by
    rw [exactEvent]
    simpa only [GlobalFifoStep, Scoped.Async.Event.ofCfsm_toCfsm] using matched
  obtain ⟨_, _, afterQueues⟩ := step_projects_queues matched projection
  refine ⟨residual, target, typeStep, globalStep, implements, associated, ?_,
    matched.preserves_distinctLabels typed.distinct, BalancedWith.step typed.balanced matched, ⟨_, afterQueues⟩⟩
  intro role
  exact contextStep.valid_endpoints Scoped.Local.observes_functional observes endpointValid
    (TypingContext.ofConfiguration_endpoint residual role)

/-- If the associated global state can step, the process network has a
step with a matching global transition and preserves top-down typing. -/
theorem TopDownTyped.session_fidelity {valid : LocalType → Prop}
    (progress : ∀ source, valid source →
      ∃ head, Scoped.Local.observes source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next)
    {network : Network} {types : Types} {global proposedResidual : Runtime} {proposed : Scoped.Async.FifoEvent n Label SortName}
    (typed : TopDownTyped valid network types global)
    (proposedStep : GlobalFifoStep Eq proposed global proposedResidual) :
    ∃ event : ProcEvent, ∃ after residual target,
      Configuration.step event network after ∧ GlobalFifoStep Eq event.erase global target ∧
        TopDownTyped valid after residual target := by
  have observes (source : LocalType) (holds : valid source) :
      ∃ head, Scoped.Local.observes source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  have endpointValid {role : Fin n} {source : LocalType}
      (present : (TypingContext.ofConfiguration types).endpoint role = some source) : valid source :=
    Option.some.inj present ▸ typed.endpoints role
  obtain ⟨_, projection⟩ := typed.queues
  obtain ⟨_, _, enabled⟩ := typed.associated.has_step (fun _ => rfl) (fun first second => first.trans second)
    Scoped.Local.observes_functional observes endpointValid proposedStep typed.balanced projection
  obtain ⟨_, typeStep⟩ := (ConfigurationView.ofConfiguration types).can_step enabled
  obtain ⟨event, after, moved, _⟩ := Configuration.canServe typed.implements typeStep
  obtain ⟨residual, target, _, matched, preserved⟩ := typed.subject_reduction progress moved
  exact ⟨event, after, residual, target, moved, matched, preserved⟩

/-- Liveness of the associated journal context transfers to the
concrete process network. -/
theorem TopDownTyped.process_live {valid : LocalType → Prop}
    {network : Network} {types : Types} {global : Runtime}
    (typed : TopDownTyped valid network types global)
    (live : ContextLive (subsort := Eq) (observe := Scoped.Local.observes) (TypingContext.ofConfiguration types)) :
    ProcessLive network :=
  TypeLive.processLive live.to_configuration typed.implements

omit [DecidableEq Label] in

private theorem initial_context_eq (endpoints : Scoped.Async.Endpoints n Label SortName) :
    TypingContext.ofConfiguration (Scoped.Async.Configuration.initial endpoints) =
      fun role => some ([], endpoints role) := by
  let queues : SenderQueues n (Label × List SortName) := fun _ => []
  have valid : queues.Valid := fun _ => rfl
  have congruent := ((SenderQueues.fifos_eq_iff (SenderQueues.ofFifos_valid Cfsm.emptyQueues) valid).mp
    (SenderQueues.fifos_ofFifos Cfsm.emptyQueues))
  funext role
  have empty := (congruent role).eq_nil rfl
  exact congrArg (fun queue => some (queue, endpoints role)) empty

/-- Executable projections give live process implementations at equality
payloads, including pointwise optimisation by asynchronous subtyping. -/
theorem initial_process_live_of_projections [DecidableEq SortName]
    {programs : Programs n Label Value}
    {protocol : Scoped.Global (Fin n) Label SortName 0}
    {candidate expected : Scoped.Async.Endpoints n Label SortName}
    (wellFormed : RuntimeWellFormedWith (PayloadSubsort Eq) (Scoped.Async.initial protocol))
    (projected : ∀ role, Scoped.Global.projectFull role protocol = some (expected role))
    (subtypes : ∀ role, Scoped.Local.Async.AsyncSub Scoped.Local.observes Scoped.Local.observes
      (candidate role) (expected role))
    (validCandidate : ∀ role, (candidate role).guarded ∧ (candidate role).distinctLabels ∧
      Scoped.Global.peersDistinct role (candidate role))
    (validExpected : ∀ role, (expected role).guarded ∧ (expected role).distinctLabels ∧
      Scoped.Global.peersDistinct role (expected role))
    (typed : ∀ role, Typed (programs role) (candidate role)) :
    ProcessLive (Configuration.initial programs) := by
  have projectedLive := initial_projections_live (fun _ => rfl) (fun first second => first.trans second)
    wellFormed projected
  have expectedLive : ContextLive (subsort := Eq) (observe := Scoped.Local.observes)
      (TypingContext.ofConfiguration (Scoped.Async.Configuration.initial expected)) :=
    (initial_context_eq expected).symm ▸ projectedLive
  have candidateLive := ContextLive.of_scoped_async_subtypes
    (candidate := Scoped.Async.Configuration.initial candidate) (expected := Scoped.Async.Configuration.initial expected)
    subtypes validCandidate validExpected rfl expectedLive
  exact TypeLive.processLive candidateLive.to_configuration (Configuration.initial_implements typed)

end Mpst.Process.Async
