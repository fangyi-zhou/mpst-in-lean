import Mpst.Scoped.Async.Association.Configuration
import Mpst.Scoped.Async.Association.Context.ErasureReplay

namespace Mpst.Scoped.Async.Association

open Local (Alternative Head Observe ObservedStep)
open Local.Async (Action AsyncSubSubsort)

variable {n : Nat} {Label SortName Control : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Control}

local notation "Types" => Configuration n Label SortName Control

private theorem validated_erase {source : Control} (valid : observe.Validated source) :
    observe.erasePayloads.Validated source := by
  obtain ⟨invariant, initial, progress⟩ := valid
  refine ⟨invariant, initial, ?_⟩
  intro state holds
  obtain ⟨head, seen, labels, children⟩ := progress state holds
  refine ⟨head.erasePayloads, ⟨head, seen, rfl⟩, by simpa using labels, ?_⟩
  intro alt belongs
  cases head with
  | «end» => cases belongs
  | choice direction other first rest =>
    change alt ∈ (first :: rest).map Alternative.erasePayloads at belongs
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp belongs
    exact children original member

private theorem observed_step_before_erase {direction : Direction} {other : Fin n} {label : Label}
    {sorts : List Unit} {source target : Control}
    (moved : ObservedStep observe.erasePayloads direction other label sorts source target) :
    ∃ actual, ObservedStep observe direction other label actual source target := by
  obtain ⟨_, ⟨original, seen, rfl⟩, chosen⟩ := moved
  let action : Action (Fin n) Label Unit := ⟨direction, other, label, sorts⟩
  obtain ⟨actual, same, step⟩ := Head.Step.of_erased (action := action) chosen
  have side : actual.direction = direction := congrArg Action.direction same
  have peer : actual.peer = other := congrArg Action.peer same
  have name : actual.label = label := congrArg Action.label same
  rw [side, peer, name] at step
  exact ⟨actual.sorts, original, seen, step⟩

private theorem peers_distinct_erase {role : Fin n} {source : Control}
    (separate : EndpointTransition.PeersDistinct (ObservedStep observe) role source) :
    EndpointTransition.PeersDistinct (ObservedStep observe.erasePayloads) role source := by
  intro trace current next direction other label sorts walked action
  induction walked with
  | empty =>
    obtain ⟨_, actual⟩ := observed_step_before_erase action
    exact separate .empty actual
  | @cons earlier start middle finish rest moved _ ih =>
    obtain ⟨payloads, typed⟩ := observed_step_before_erase moved
    let original : Action (Fin n) Label SortName := ⟨earlier.direction, earlier.peer, earlier.label, payloads⟩
    exact ih (fun continuation step => separate (.cons (event := original) typed continuation) step) action

private def eraseConfiguration (types : Types) : Configuration n Label Unit Control :=
  ⟨types.endpoints, fun channel => (types.queues channel).map eraseMessagePayload⟩

private theorem ofConfiguration_erase (types : Types) :
    (TypingContext.ofConfiguration types).erasePayloads = TypingContext.ofConfiguration (eraseConfiguration types) := by
  funext role
  have queues := congrFun (SenderQueues.ofFifos_map eraseMessagePayload types.queues) role
  exact congrArg (fun queue => some (queue, types.endpoints role)) queues.symm

private theorem erase_configuration_live (functional : observe.Functional) {types : Types}
    (valid : ∀ role, observe.Validated (types.endpoints role))
    (safe : ContextSafe (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration types))
    (live : ContextLive (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration types)) :
    ContextLive (subsort := Eq) (observe := observe.erasePayloads) (TypingContext.ofConfiguration (eraseConfiguration types)) := by
  let validState (source : Control) := ∃ role, (valid role).choose source
  have progress (source : Control) (holds : validState source) :
      ∃ head, observe source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, validState alt.next := by
    obtain ⟨role, accepted⟩ := holds
    obtain ⟨head, seen, labels, children⟩ := (valid role).choose_spec.2 source accepted
    exact ⟨head, seen, labels, fun alt present => ⟨role, children alt present⟩⟩
  rw [← ofConfiguration_erase]
  apply live.erasePayloads functional progress ?_ safe
  intro role source present
  exact ⟨role, (Option.some.inj present) ▸ (valid role).choose_spec.1⟩

/-- On total safe journal contexts, pointwise asynchronous replacement
and covariant narrowing of initial queue payloads preserve fair liveness. -/
theorem ContextLive.of_observed_async_subsorts
    (functional : observe.Functional) {candidate expected : Types}
    (subtypes : ∀ role, AsyncSubSubsort subsort observe observe (candidate.endpoints role) (expected.endpoints role))
    (validCandidate : ∀ role, observe.Validated (candidate.endpoints role) ∧
      EndpointTransition.PeersDistinct (ObservedStep observe) role (candidate.endpoints role))
    (validExpected : ∀ role, observe.Validated (expected.endpoints role) ∧
      EndpointTransition.PeersDistinct (ObservedStep observe) role (expected.endpoints role))
    (queues : QueueSubtype subsort candidate.queues expected.queues)
    (safeCandidate : ContextSafe (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration candidate))
    (safeExpected : ContextSafe (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration expected))
    (live : ContextLive (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration expected)) :
    ContextLive (subsort := subsort) (observe := observe) (TypingContext.ofConfiguration candidate) := by
  have queueEq : (eraseConfiguration candidate).queues = (eraseConfiguration expected).queues := by
    funext channel
    exact ListRelated.eq_iff.mp ((queues channel).map eraseMessagePayload (fun same => Prod.ext same.1 rfl))
  have validErased {types : Types}
      (valid : ∀ role, observe.Validated (types.endpoints role) ∧
        EndpointTransition.PeersDistinct (ObservedStep observe) role (types.endpoints role)) :
      ∀ role, observe.erasePayloads.Validated ((eraseConfiguration types).endpoints role) ∧
        EndpointTransition.PeersDistinct (ObservedStep observe.erasePayloads) role ((eraseConfiguration types).endpoints role) :=
    fun role => ⟨validated_erase (valid role).1, peers_distinct_erase (valid role).2⟩
  apply ContextLive.of_payload_erasure safeCandidate
  rw [ofConfiguration_erase]
  exact ContextLive.of_observed_async_subtypes (observe.erasePayloads_functional functional)
    (candidate := eraseConfiguration candidate) (expected := eraseConfiguration expected)
    (fun role => (subtypes role).erasePayloads) (validErased validCandidate) (validErased validExpected) queueEq
    (erase_configuration_live functional (fun role => (validExpected role).1) safeExpected live)

end Mpst.Scoped.Async.Association
