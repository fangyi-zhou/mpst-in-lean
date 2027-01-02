import Mpst.Scoped.Async.Association.Liveness.Observed
import Mpst.Scoped.Async.Association.Variance.SubtypingTransport

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "Types" => Configuration n Label SortName
local notation "Endpoint" => Async.Endpoint n Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "TypedLive" => ContextLive (subsort := subsort) (observe := Local.observes)
local notation "Safe" => ContextSafe (subsort := subsort) (observe := Local.observes)

/-- The scoped endpoint validators establish the observed-control
hypotheses used by general journal contexts. -/
theorem scoped_validated {role : Fin n} {endpoint : Endpoint}
    (guarded : endpoint.guarded) (labels : endpoint.distinctLabels)
    (peers : Global.peersDistinct role endpoint) :
    Observe.Validated Local.observes endpoint ∧
      EndpointTransition.PeersDistinct (Local.ObservedStep Local.observes) role endpoint := by
  have observedSteps : Local.ObservedStep (Local.observes (Role := Fin n) (Label := Label) (SortName := SortName)) =
      Local.Step (depth := 0) := by
    funext direction other label sorts start finish
    exact propext Local.observes_step_iff
  refine ⟨Local.validated_observations guarded labels, ?_⟩
  rw [observedSteps]
  exact Global.peersDistinct_transition peers

/-- In safe scoped contexts, pointwise asynchronous replacement and
covariant narrowing of initial FIFO payloads preserve fair liveness. -/
theorem ContextLive.of_scoped_async_subsorts {candidate expected : Types}
    (subtypes : ∀ role, Local.Async.AsyncSubSubsort subsort Local.observes Local.observes
      (candidate.endpoints role) (expected.endpoints role))
    (validCandidate : ∀ role, (candidate.endpoints role).guarded ∧ (candidate.endpoints role).distinctLabels ∧
      Global.peersDistinct role (candidate.endpoints role))
    (validExpected : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (queues : QueueSubtype subsort candidate.queues expected.queues)
    (safeCandidate : Safe (TypingContext.ofConfiguration candidate))
    (safeExpected : Safe (TypingContext.ofConfiguration expected))
    (live : TypedLive (TypingContext.ofConfiguration expected)) :
    TypedLive (TypingContext.ofConfiguration candidate) := by
  have observedValid {types : Types}
      (valid : ∀ role, (types.endpoints role).guarded ∧ (types.endpoints role).distinctLabels ∧
        Global.peersDistinct role (types.endpoints role)) :
      ∀ role, Observe.Validated Local.observes (types.endpoints role) ∧
        EndpointTransition.PeersDistinct (Local.ObservedStep Local.observes) role (types.endpoints role) :=
    fun role => scoped_validated (valid role).1 (valid role).2.1 (valid role).2.2
  exact ContextLive.of_observed_async_subsorts Local.observes_functional subtypes
    (observedValid validCandidate) (observedValid validExpected) queues safeCandidate safeExpected live

/-- Successful executable projections remain associated when replaced by
validated asynchronous subtypes, with idle entries outside the protocol. -/
theorem initial_projection_subtypes_associated [DecidableEq SortName]
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {protocol : Global (Fin n) Label SortName 0} {candidate expected : Endpoints n Label SortName}
    (projected : ∀ role, Global.projectFull role protocol = some (expected role))
    (subtypes : ∀ role, Local.Async.AsyncSubSubsort subsort Local.observes Local.observes (candidate role) (expected role))
    (validCandidate : ∀ role, (candidate role).guarded ∧ (candidate role).distinctLabels) :
    AssociatedContext subsort Local.observes Local.Async.Tree.observes (initial protocol)
      (fun role => some ([], candidate role)) := by
  have hasProjection := associated_initial_projections reflexive projected
  constructor
  · intro role _
    obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
    exact ⟨([], candidate role), [], tree, rfl, projection, SenderQueueSubtype.refl subsort reflexive [],
      (subtypes role).transport_right subsort Local.Async.Tree.observes_functional transitive
        (Local.Async.SyncSubSubsort.of_sync subsort reflexive same.half.sync)⟩
  · intro role idle entry present
    cases Option.some.inj present
    obtain ⟨invariant, initial, progress⟩ :=
      Local.validated_observations (validCandidate role).1 (validCandidate role).2
    have visible source (holds : invariant source) :
        ∃ head, Local.observes source head ∧ ∀ alt ∈ head.alternatives, invariant alt.next := by
      obtain ⟨head, seen, _, children⟩ := progress source holds
      exact ⟨head, seen, children⟩
    obtain ⟨_, selected⟩ := Local.Async.Prunes.exists_of_progress visible .send initial
    have referenceEnd := (hasProjection.idleOutside role idle ([], expected role) rfl).2
    exact ⟨rfl, (subtypes role).observes_end subsort selected referenceEnd⟩

/-- Replacing the computed projections of a well-formed source by
validated asynchronous subtypes preserves safety, deadlock freedom, and
fair liveness from empty queues. -/
theorem initial_projection_subtypes_properties [DecidableEq SortName]
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {protocol : Global (Fin n) Label SortName 0} {candidate expected : Endpoints n Label SortName}
    (wellFormed : RuntimeWellFormedWith (PayloadSubsort subsort) (initial protocol))
    (projected : ∀ role, Global.projectFull role protocol = some (expected role))
    (subtypes : ∀ role, Local.Async.AsyncSubSubsort subsort Local.observes Local.observes (candidate role) (expected role))
    (validCandidate : ∀ role, (candidate role).guarded ∧ (candidate role).distinctLabels ∧
      Global.peersDistinct role (candidate role)) :
    Safe (fun role => some ([], candidate role)) ∧
      ContextDeadlockFree (subsort := subsort) (observe := Local.observes) (fun role => some ([], candidate role)) ∧
      TypedLive (fun role => some ([], candidate role)) := by
  have assoc := initial_projection_subtypes_associated reflexive transitive projected subtypes
    (fun role => ⟨(validCandidate role).1, (validCandidate role).2.1⟩)
  have valid : TypingContext.Valid (fun role => some ([], candidate role)) Local.observes := by
    refine ⟨fun _ => rfl, ?_⟩
    intro role source present
    have same : candidate role = source := Option.some.inj present
    rw [← same]
    exact scoped_validated (validCandidate role).1 (validCandidate role).2.1 (validCandidate role).2.2
  exact assoc.properties reflexive transitive Local.observes_functional valid
    wellFormed.distinct wellFormed.balanced.1 (initial_projects_queues protocol)

end Mpst.Scoped.Async.Association
