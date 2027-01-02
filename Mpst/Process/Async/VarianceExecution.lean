import Mpst.Process.Async.Variance
import Mpst.Scoped.Async.Association.Context.ErasureReplay

namespace Mpst.Process

open Scoped.Async.Association
open Scoped.Local (Alternative Observe)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}
variable {subsort : SortName → SortName → Prop}

local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "LocalType" => Scoped.Async.Endpoint n Label SortName
local notation "ProcEvent" => Event n Label Value
local notation "ErasedContext" => TypingContext n Label Unit LocalType
local notation "Observer" => (Scoped.Local.observes : Observe (Fin n) Label SortName LocalType)
local notation "ErasedStep" => ContextStep Eq (Observe.erasePayloads Observer)

/-- A communication with its concrete value and payload sorts erased. -/
def Event.erasePayloads (event : ProcEvent) : Scoped.Async.FifoEvent n Label Unit :=
  eraseEventPayloads event.erase

/-- A process network implements some safe typed context with the given
payload-free observations and FIFO labels. -/
def Configuration.ImplementsErased (subsort : SortName → SortName → Prop) (network : Network)
    (erased : ErasedContext) : Prop :=
  ∃ types : Types, network.Implements types ∧
    ContextSafe (subsort := subsort) (observe := Observer) (TypingContext.ofConfiguration types) ∧
    (TypingContext.ofConfiguration types).erasePayloads = erased

private theorem Configuration.ImplementsErased.step {cast : PayloadCast subsort Value}
    {event : ProcEvent} {before after : Network} {other : ErasedContext}
    (moved : Configuration.stepWith cast event before after) (related : before.ImplementsErased subsort other) :
    ∃ next, ErasedStep event.erasePayloads other next ∧ after.ImplementsErased subsort next := by
  obtain ⟨types, typed, safe, rfl⟩ := related
  obtain ⟨residual, action, performed, nextTyped, direction, channel, label, _⟩ :=
    Configuration.stepWith_preservation moved typed
  have same : eraseEventPayloads action = event.erasePayloads := by
    simp [eraseEventPayloads, Event.erasePayloads, Event.erase, eraseMessagePayload, Message.erase, direction, channel, label]
  exact ⟨_, same ▸ performed.erasePayloads, residual, nextTyped, fun later => safe (.cons performed later), rfl⟩

private theorem Configuration.ImplementsErased.canServe (cast : PayloadCast subsort Value)
    {network : Network} {other target : ErasedContext} {event : Scoped.Async.FifoEvent n Label Unit}
    (related : network.ImplementsErased subsort other) (enabled : ErasedStep event other target) :
    ∃ actual : ProcEvent, ∃ next, Configuration.stepWith cast actual network next ∧ actual.erasePayloads.Serves event := by
  obtain ⟨types, typed, safe, rfl⟩ := related
  obtain ⟨actual, residual, same, performed⟩ := enabled.enabled_before_erasure safe
  obtain ⟨wire, next, moved, serves⟩ := Configuration.canServeWith cast typed performed
  exact ⟨wire, next, moved, same ▸ serves⟩

/-- Every maximal process execution is matched by an execution of its
payload-free typed context. The typed witness retains the actual queue
signatures and the invariant of context safety at every cut. -/
theorem Configuration.execution_preservationWith {cast : PayloadCast subsort Value}
    (run : Cfsm.Execution (Configuration.stepWith (n := n) (Label := Label) cast))
    {types : Types} (typed : (run.states 0).Implements types)
    (safe : ContextSafe (subsort := subsort) (observe := Observer) (TypingContext.ofConfiguration types)) :
    ∃ erased : Cfsm.Execution ErasedStep,
      erased.states 0 = (TypingContext.ofConfiguration types).erasePayloads ∧
      (∀ i, erased.events i = (run.events i).map Event.erasePayloads) ∧
      ∀ i, (run.states i).ImplementsErased subsort (erased.states i) := by
  apply run.simulate Event.erasePayloads (Configuration.ImplementsErased subsort)
    Configuration.ImplementsErased.step ?_ ⟨types, typed, safe, rfl⟩
  intro _ _ _ _ related available
  obtain ⟨wire, next, moved, _⟩ := related.canServe cast available
  exact ⟨wire, next, moved⟩

/-- Fairness transfers to the payload-free typed execution. -/
theorem Configuration.erased_fairWith {cast : PayloadCast subsort Value}
    {run : Cfsm.Execution (Configuration.stepWith (n := n) (Label := Label) cast)}
    {erased : Cfsm.Execution ErasedStep} (fair : run.Fair)
    (events : ∀ i, erased.events i = (run.events i).map Event.erasePayloads)
    (typed : ∀ i, (run.states i).ImplementsErased subsort (erased.states i)) : erased.Fair := by
  apply fair.simulate events typed (Configuration.ImplementsErased.canServe cast)
  intro later requested serves
  exact ⟨serves.1, serves.2.1, fun receives => congrArg (eraseMessagePayload ∘ Message.erase) (serves.2.2 receives)⟩

namespace Async

/-- Concrete FIFO and waiting-input liveness for variance-aware process steps. -/
def ProcessLiveWith (cast : PayloadCast subsort Value) (network : Network) : Prop :=
  Cfsm.Live (Configuration.stepWith cast) Configuration.queues
    (fun state channel => WaitsFor (state.programs channel.receiver) channel.sender) network

theorem processLiveWith_eq_iff {network : Network} :
    ProcessLiveWith (PayloadCast.equality Value) network ↔ ProcessLive network := by
  have same : Configuration.stepWith (n := n) (Label := Label) (PayloadCast.equality Value) =
      Configuration.step := by
    funext event before after
    exact propext Configuration.stepWith_eq_iff
  simp only [ProcessLiveWith, ProcessLive, same]

/-- Liveness of the erased context ensures that every concrete FIFO head
is consumed and every waiting process eventually receives. -/
theorem process_execution_live_of_erasedWith {cast : PayloadCast subsort Value}
    {run : Cfsm.Execution (Configuration.stepWith (n := n) (Label := Label) cast)}
    {erased : Cfsm.Execution ErasedStep} (live : ContextExecutionLive erased)
    (events : ∀ i, erased.events i = (run.events i).map Event.erasePayloads)
    (implements : ∀ i, (run.states i).ImplementsErased subsort (erased.states i)) :
    run.Live Configuration.queues (fun state channel => WaitsFor (state.programs channel.receiver) channel.sender) := by
  constructor
  · intro i channel message tail queued
    obtain ⟨types, typed, _, equal⟩ := implements i
    have erasedHead : (erased.states i).queues.fifos channel =
        (message.label, []) :: (tail.map (eraseMessagePayload ∘ Message.erase)) := by
      rw [← equal, TypingContext.fifo_erasePayloads, TypingContext.ofConfiguration_queues, SenderQueues.fifos_ofFifos,
        ← typed.2 channel, queued, List.map_map]
      rfl
    obtain ⟨j, later, _, receives⟩ := live.queued i channel message.label [] _ erasedHead
    rw [events] at receives
    obtain ⟨⟨direction, actualChannel, concrete⟩, emitted, exactEvent⟩ := Option.map_eq_some_iff.mp receives
    have receiving : direction = .receive := congrArg Cfsm.Event.direction exactEvent
    have sameChannel : actualChannel = channel := congrArg Cfsm.Event.channel exactEvent
    subst direction
    subst actualChannel
    obtain ⟨k, first, _, atHead⟩ := run.first_receive_head Configuration.queues (fun move => move.2.2) queued later emitted
    exact ⟨k, first, atHead⟩
  · intro i channel waiting
    obtain ⟨types, typed, _, equal⟩ := implements i
    obtain ⟨_, _, _, ready⟩ := waiting.type_ready (typed.1 channel.receiver)
    obtain ⟨head, observed, chosen⟩ := Scoped.Local.observes_step_iff.mpr ready
    cases chosen with
    | choose member =>
      have present : (erased.states i).endpoint channel.receiver = some (types.endpoints channel.receiver) := by
        rw [← equal, TypingContext.endpoint_erasePayloads, TypingContext.ofConfiguration_endpoint]
      obtain ⟨j, later, _, receives⟩ := live.input i channel _ _ _ present ⟨_, observed, rfl⟩
      rw [events] at receives
      obtain ⟨⟨direction, actualChannel, concrete⟩, emitted, exactEvent⟩ := Option.map_eq_some_iff.mp receives
      have receiving : direction = .receive := congrArg Cfsm.Event.direction exactEvent
      have sameChannel : actualChannel = channel := congrArg Cfsm.Event.channel exactEvent
      subst direction
      subst actualChannel
      exact ⟨j, later, concrete, emitted⟩


/-- A safe and live typed context transfers fair liveness to any of its
concrete implementations with value coercions. -/
theorem _root_.Mpst.Scoped.Async.Association.ContextLive.processLiveWith
    (cast : PayloadCast subsort Value) {network : Network} {types : Types} {valid : LocalType → Prop}
    (progress : ∀ source, valid source → ∃ head, Observer source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (initial : ∀ role, valid (types.endpoints role))
    (safe : ContextSafe (subsort := subsort) (observe := Observer) (TypingContext.ofConfiguration types))
    (live : ContextLive (subsort := subsort) (observe := Observer) (TypingContext.ofConfiguration types))
    (typed : network.Implements types) : ProcessLiveWith cast network := by
  have erasedLive := live.erasePayloads Scoped.Local.observes_functional (before := TypingContext.ofConfiguration types) progress
    (fun {role source} present => Option.some.inj present ▸ initial role) safe
  intro run starts fair
  obtain ⟨erased, begins, events, implements⟩ := Configuration.execution_preservationWith run (starts.symm ▸ typed) safe
  exact process_execution_live_of_erasedWith (erasedLive erased begins (Configuration.erased_fairWith fair events implements)) events implements

end Async
end Mpst.Process
