import Mpst.Scoped.AsyncAssociationConfiguration
import Mpst.Scoped.AsyncAssociationEndpointMap
import Mpst.Scoped.AsyncAssociationErasureReplay
import Mpst.Scoped.AsyncAssociationProjectionLiveness
import Mpst.Scoped.AsyncAssociationSubtypingTransport
import Mpst.Scoped.PayloadErasure

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "Types" => Configuration n Label SortName
local notation "Endpoint" => Async.Endpoint n Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "TypedLive" => ContextLive (subsort := subsort) (observe := Local.observes)
local notation "Safe" => ContextSafe (subsort := subsort) (observe := Local.observes)

omit [DecidableEq Label] in
private theorem ofConfiguration_erasePayloads (types : Types) :
    (TypingContext.ofConfiguration types).erasePayloads.mapEndpoints Term.erasePayloads =
      TypingContext.ofConfiguration
        ⟨fun role => (types.endpoints role).erasePayloads, fun channel => (types.queues channel).map eraseMessagePayload⟩ := by
  funext role
  have queues := congrFun (SenderQueues.ofFifos_map eraseMessagePayload types.queues) role
  rw [TypingContext.ofConfiguration, queues]
  rfl

private theorem erase_configuration_live {expected : Types}
    (valid : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels)
    (safe : Safe (TypingContext.ofConfiguration expected)) (live : TypedLive (TypingContext.ofConfiguration expected)) :
    ContextLive (subsort := Eq)
      (observe := Observe.erasePayloads (Local.observes (Role := Fin n) (Label := Label) (SortName := SortName)))
      (TypingContext.ofConfiguration expected).erasePayloads := by
  obtain ⟨invariant, validEndpoints, progress⟩ := validated_endpoints_observations valid
  apply live.erasePayloads Local.observes_functional progress ?_ safe
  intro role source present
  exact (Option.some.inj present) ▸ validEndpoints role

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
  let erased (types : Types) : Configuration n Label Unit :=
    ⟨fun role => (types.endpoints role).erasePayloads, fun channel => (types.queues channel).map eraseMessagePayload⟩
  have eraseValid {types : Types} (valid : ∀ role, (types.endpoints role).guarded ∧ (types.endpoints role).distinctLabels ∧
      Global.peersDistinct role (types.endpoints role)) :
      ∀ role, ((erased types).endpoints role).guarded ∧ ((erased types).endpoints role).distinctLabels ∧
        Global.peersDistinct role ((erased types).endpoints role) := by
    intro role
    simpa [erased, Global.peersDistinct] using valid role
  have queueEq : (erased candidate).queues = (erased expected).queues := by
    funext channel
    exact ListRelated.eq_iff.mp ((queues channel).map eraseMessagePayload
      (fun related => Prod.ext related.1 rfl))
  have expectedLive := erase_configuration_live (fun role => ⟨(validExpected role).1, (validExpected role).2.1⟩)
    safeExpected live
  have mappedLive := (ContextLive.mapEndpoints_iff Local.observes_erasure_translates).mpr expectedLive
  rw [ofConfiguration_erasePayloads] at mappedLive
  have erasedLive := ContextLive.of_scoped_async_subtypes
    (candidate := erased candidate) (expected := erased expected) (fun role => (subtypes role).eraseScopedPayloads)
    (eraseValid validCandidate) (eraseValid validExpected) queueEq mappedLive
  apply ContextLive.of_payload_erasure safeCandidate
  apply (ContextLive.mapEndpoints_iff Local.observes_erasure_translates).mp
  rw [ofConfiguration_erasePayloads]
  exact erasedLive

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
  have validExpected (role : Fin n) :
      (expected role).guarded ∧ (expected role).distinctLabels ∧ Global.peersDistinct role (expected role) := by
    have guarded := Global.projectFull_guarded (projected role)
    have unique := Global.projectFull_distinctLabels (projected role)
    refine ⟨guarded, unique, Local.Async.allGuards_of_maximal_paths guarded unique ?_⟩
    intro path follows index action present self
    obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
    have treePath := follows.of_bisimilar Local.observes_functional same
    have avoiding := projection.avoids_self (ListRelated.refl reflexive) wellFormed.balanced.1
    exact treePath.avoids avoiding ⟨index, action, present, self.symm⟩
  obtain ⟨valid, candidates, progress⟩ :=
    validated_endpoints_observations (endpoints := candidate)
      (fun role => ⟨(validCandidate role).1, (validCandidate role).2.1⟩)
  have visible source (holds : valid source) :
      ∃ head, Local.observes source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  have candidateValid {role : Fin n} {source : Endpoint}
      (present : TypingContext.endpoint (fun role => some ([], candidate role) : Context) role = some source) : valid source :=
    (Option.some.inj present) ▸ candidates role
  have hasProjection := associated_initial_projections reflexive projected
  have assoc : AssociatedContext subsort Local.observes Local.Async.Tree.observes (initial protocol)
      (fun role => some ([], candidate role)) := by
    constructor
    · intro role _
      obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
      exact ⟨([], candidate role), [], tree, rfl, projection, SenderQueueSubtype.refl subsort reflexive [],
        (subtypes role).transport_right subsort Local.Async.Tree.observes_functional transitive
          (Local.Async.SyncSubSubsort.of_sync subsort reflexive same.half.sync)⟩
    · intro role idle entry present
      cases Option.some.inj present
      obtain ⟨pruned, selected⟩ := Local.Async.Prunes.exists_of_progress visible .send (candidates role)
      have referenceEnd := (hasProjection.idleOutside role idle ([], expected role) rfl).2
      exact ⟨rfl, (subtypes role).observes_end subsort selected referenceEnd⟩
  let queues := initial_projects_queues protocol
  have candidateSafe : Safe (fun role => some ([], candidate role)) :=
    assoc.safe reflexive transitive Local.observes_functional progress candidateValid
      wellFormed.distinct wellFormed.balanced.1 queues
  have candidateDeadlockFree : ContextDeadlockFree (subsort := subsort) (observe := Local.observes)
      (fun role => some ([], candidate role)) :=
    assoc.deadlock_free reflexive transitive Local.observes_functional progress candidateValid
      wellFormed.distinct wellFormed.balanced.1 queues
  obtain ⟨validRef, refs, progressRef⟩ :=
    validated_endpoints_observations (endpoints := expected)
      (fun role => ⟨(validExpected role).1, (validExpected role).2.1⟩)
  have referenceValid {role : Fin n} {source : Endpoint}
      (present : TypingContext.endpoint (fun role => some ([], expected role) : Context) role = some source) : validRef source :=
    (Option.some.inj present) ▸ refs role
  have referenceSafe : Safe (fun role => some ([], expected role)) :=
    hasProjection.safe reflexive transitive Local.observes_functional progressRef referenceValid
      wellFormed.distinct wellFormed.balanced.1 queues
  have referenceLive := initial_projections_live reflexive transitive wellFormed projected
  refine ⟨candidateSafe, candidateDeadlockFree, ?_⟩
  rw [← TypingContext.ofConfiguration_initial candidate]
  exact ContextLive.of_scoped_async_subsorts
    (candidate := Configuration.initial candidate) (expected := Configuration.initial expected)
    subtypes validCandidate validExpected (QueueSubtype.refl subsort reflexive Cfsm.emptyQueues)
    ((TypingContext.ofConfiguration_initial candidate).symm ▸ candidateSafe) ((TypingContext.ofConfiguration_initial expected).symm ▸ referenceSafe)
    ((TypingContext.ofConfiguration_initial expected).symm ▸ referenceLive)

end Mpst.Scoped.Async.Association
