import Mpst.Scoped.AsyncAssociationLiveness
import Mpst.Scoped.AsyncSubtypingSoundness

namespace Mpst.Scoped.Async.Association

variable {n : Nat} {Label SortName : Type}

local notation "Types" => Configuration n Label SortName
local notation "Context" => TypingContext n Label SortName (Endpoint n Label SortName)
local notation "Fifo" => FifoEvent n Label SortName
local notation "Step" => ContextStep (n := n) (Label := Label) (SortName := SortName) Eq Local.observes

private abbrev Waiting (state : Types) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

/-- The total endpoint and channel-FIFO representation of a context. -/
structure ConfigurationView (context : Context) (configuration : Types) : Prop where
  endpoints : ∀ role, context.endpoint role = some (configuration.endpoints role)
  queues : context.queues.fifos = configuration.queues

theorem ConfigurationView.ofConfiguration (configuration : Types) :
    ConfigurationView (TypingContext.ofConfiguration configuration) configuration :=
  ⟨fun _ => rfl, SenderQueues.fifos_ofFifos configuration.queues⟩

theorem TypingContext.ofConfiguration_initial (endpoints : Endpoints n Label SortName) :
    TypingContext.ofConfiguration (Configuration.initial endpoints) = (fun role => some ([], endpoints role)) := by
  let queues : SenderQueues n (Label × List SortName) := fun _ => []
  have valid : queues.Valid := fun _ => rfl
  have congruent := ((SenderQueues.fifos_eq_iff (SenderQueues.ofFifos_valid Cfsm.emptyQueues) valid).mp
    (SenderQueues.fifos_ofFifos Cfsm.emptyQueues))
  funext role
  have empty := (congruent role).eq_nil rfl
  exact congrArg (fun queue => some (queue, endpoints role)) empty

private theorem ConfigurationView.unique {context : Context} {first last : Types}
    (left : ConfigurationView context first) (right : ConfigurationView context last) : first = last := by
  have endpoints : first.endpoints = last.endpoints :=
    funext fun role => Option.some.inj ((left.endpoints role).symm.trans (right.endpoints role))
  have queues := left.queues.symm.trans right.queues
  cases first
  cases last
  congr

private theorem ConfigurationView.exists_of_total (context : Context)
    (total : ∀ role, (context role).isSome) :
    ∃ configuration, ConfigurationView context configuration := by
  let endpoints role := ((context role).get (total role)).2
  refine ⟨⟨endpoints, context.queues.fifos⟩, ?_, rfl⟩
  intro role
  cases found : context role with
  | none =>
    have impossible := total role
    simp [found] at impossible
  | some entry => simp [TypingContext.endpoint, found, endpoints]

theorem ConfigurationView.step {before after : Context} {source target : Types} {event : Fifo}
    (first : ConfigurationView before source) (last : ConfigurationView after target)
    (moved : Step event before after) : Configuration.step event source target := by
  obtain ⟨_, _, present, next, localStep⟩ := moved.endpoints
  rw [first.endpoints] at present
  rw [last.endpoints] at next
  obtain rfl := Option.some.inj present
  obtain rfl := Option.some.inj next
  refine ⟨Local.observes_step_iff.mp localStep, ?_, ?_⟩
  · intro role away
    exact Option.some.inj ((last.endpoints role).symm.trans
      ((moved.unchanged role away).trans (first.endpoints role)))
  · simpa only [first.queues, last.queues] using moved.fifo_step_eq

private theorem ConfigurationView.enabled {before : Context} {source target : Types} {event : Fifo}
    (view : ConfigurationView before source)
    (moved : Configuration.step event source target) : ∃ after, Step event before after := by
  have sender : (before event.channel.sender).isSome := by
    simpa [TypingContext.endpoint] using congrArg Option.isSome (view.endpoints event.channel.sender)
  obtain ⟨direction, channel, message⟩ := event
  cases direction with
  | send => exact ContextStep.send_of_endpoint (view.endpoints _) (Local.observes_step_iff.mpr moved.1)
  | receive =>
    have queued : before.queues.fifos channel = message :: target.queues channel := by
      rw [view.queues]
      exact moved.2.2.1
    exact ContextStep.receive_of_endpoint (view.endpoints _) (Local.observes_step_iff.mpr moved.1) sender
      (ListRelated.refl (fun _ => rfl) message.2) queued

/-- Any enabled journal action on a total context has a configuration step. -/
theorem ConfigurationView.can_step {before after : Context} {source : Types} {event : Fifo}
    (view : ConfigurationView before source) (moved : Step event before after) :
    ∃ target, Configuration.step event source target := by
  have total (role : Fin n) : (after role).isSome := by
    rw [← moved.same_domain Eq Local.observes role]
    simpa [TypingContext.endpoint] using congrArg Option.isSome (view.endpoints role)
  obtain ⟨target, viewed⟩ := ConfigurationView.exists_of_total after total
  exact ⟨target, view.step viewed moved⟩

/-- A scoped configuration execution is a journal execution with the
same events and canonical sender queues. -/
def _root_.Mpst.Cfsm.Execution.asTypingContext (run : Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))) :
    Cfsm.Execution Step where
  states i := TypingContext.ofConfiguration (run.states i)
  events := run.events
  follows i := by
    have moved := run.follows i
    cases emits : run.events i with
    | none =>
      rw [emits] at moved
      refine ⟨congrArg TypingContext.ofConfiguration moved.1, ?_⟩
      intro event after active
      obtain ⟨target, step⟩ := (ConfigurationView.ofConfiguration (run.states i)).can_step active
      exact moved.2 event target step
    | some event => exact contextStep_ofConfiguration_iff.mpr (Cfsm.Execution.event_step emits)

private theorem typing_context_fair {run : Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))}
    (fair : run.Fair) : run.asTypingContext.Fair := by
  intro i event after moved
  obtain ⟨target, step⟩ := (ConfigurationView.ofConfiguration (run.states i)).can_step moved
  exact fair i event target step

/-- A total journal context execution with equality payloads can be
viewed slotwise as a scoped configuration execution. -/
theorem configuration_execution
    (run : Cfsm.Execution Step) {initial : Types} (first : ConfigurationView (run.states 0) initial) :
    ∃ execution : Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName)),
      execution.states 0 = initial ∧ execution.events = run.events ∧
        (∀ i, ConfigurationView (run.states i) (execution.states i)) ∧ (run.Fair → execution.Fair) := by
  classical
  have total (i : Nat) (role : Fin n) : (run.states i role).isSome := by
    induction i with
    | zero => simpa [TypingContext.endpoint] using congrArg Option.isSome (first.endpoints role)
    | succ i previous =>
      cases emits : run.events i with
      | none =>
        have stopped := run.follows i
        rw [emits] at stopped
        exact stopped.1.symm ▸ previous
      | some event =>
        rw [← (Cfsm.Execution.event_step emits).same_domain Eq Local.observes role]
        exact previous
  let configurations i := ConfigurationView.exists_of_total (run.states i) (total i)
  let execution : Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName)) :=
    ⟨fun i => (configurations i).choose, run.events, ?_⟩
  · refine ⟨execution, (configurations 0).choose_spec.unique first, rfl,
      fun i => (configurations i).choose_spec, ?_⟩
    intro fair i event after moved
    obtain ⟨next, step⟩ := (configurations i).choose_spec.enabled moved
    exact fair i event next step
  · intro i
    have moved := run.follows i
    cases emits : run.events i with
    | none =>
      rw [emits] at moved
      have stable : ConfigurationView (run.states i) (configurations (i + 1)).choose :=
        moved.1 ▸ (configurations (i + 1)).choose_spec
      refine ⟨stable.unique (configurations i).choose_spec, ?_⟩
      intro event after enabled
      obtain ⟨next, step⟩ := (configurations i).choose_spec.enabled enabled
      exact moved.2 event next step
    | some event =>
      exact (configurations i).choose_spec.step (configurations (i + 1)).choose_spec (Cfsm.Execution.event_step emits)

/-- The existing FIFO liveness theorem applies to a total journal
context with the same endpoint states and FIFO queues. -/
theorem ContextLive.of_configuration_view {context : Context} {initial : Types}
    (view : ConfigurationView context initial)
    (live : Cfsm.Live Configuration.step Configuration.queues Waiting initial) :
    ContextLive (subsort := Eq) (observe := Local.observes) context := by
  intro run starts fair
  obtain ⟨execution, begins, events, viewed, fairExecution⟩ := configuration_execution run (starts.symm ▸ view)
  have progress := live execution begins (fairExecution fair)
  constructor
  · intro i channel label sorts rest queued
    rw [(viewed i).queues] at queued
    obtain ⟨j, later, received⟩ := progress.1 i channel (label, sorts) rest queued
    exact ⟨j, later, sorts, events ▸ received⟩
  · intro i channel source first rest present seen
    have same := Option.some.inj ((viewed i).endpoints channel.receiver |>.symm.trans present)
    have ready : Waiting (execution.states i) channel := by
      rw [Waiting, same]
      exact ⟨first.label, first.sorts, first.next,
        Local.observes_step_iff.mp ⟨_, seen, .choose (by cases first; exact List.mem_cons_self)⟩⟩
    obtain ⟨j, later, msg, received⟩ := progress.2 i channel ready
    exact ⟨j, later, msg, events ▸ received⟩

/-- Liveness transfers from a canonical journal context to its original
scoped configuration. -/
theorem ContextLive.to_configuration {initial : Types}
    (live : ContextLive (subsort := Eq) (observe := Local.observes) (TypingContext.ofConfiguration initial)) :
    Cfsm.Live Configuration.step Configuration.queues Waiting initial := by
  intro run starts fair
  have begins := congrArg TypingContext.ofConfiguration starts
  have progress := live run.asTypingContext begins (typing_context_fair fair)
  constructor
  · intro i channel message rest queued
    obtain ⟨label, sorts⟩ := message
    have actual : (run.asTypingContext.states i).queues.fifos channel = (label, sorts) :: rest :=
      (congrFun (ConfigurationView.ofConfiguration (run.states i)).queues channel).trans queued
    obtain ⟨j, later, accepted, received⟩ := progress.queued i channel label sorts rest actual
    have first := run.first_receive_head Configuration.queues (fun moved => moved.2.2) queued later received
    obtain ⟨first, waited, _, fired⟩ := first
    exact ⟨first, waited, fired⟩
  · intro i channel ready
    obtain ⟨label, sorts, next, moved⟩ := ready
    obtain ⟨_, seen, chosen⟩ := Local.observes_step_iff.mpr moved
    cases chosen with
    | choose _ => exact progress.input i channel _ _ _ rfl seen

/-- The scoped configuration replacement theorem gives journal context
liveness for replacement by an asynchronous subtype at equality payloads. -/
theorem ContextLive.of_scoped_async_subtype [DecidableEq Label]
    {candidate expected : Types} {hole : Fin n}
    (subtype : Local.Async.AsyncSub Local.observes Local.observes (candidate.endpoints hole) (expected.endpoints hole))
    (guarded : (candidate.endpoints hole).guarded) (distinct : (candidate.endpoints hole).distinctLabels)
    (valid : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (sameTypes : ∀ role, role ≠ hole → candidate.endpoints role = expected.endpoints role)
    (queues : candidate.queues = expected.queues)
    (live : ContextLive (subsort := Eq) (observe := Local.observes) (TypingContext.ofConfiguration expected)) :
    ContextLive (subsort := Eq) (observe := Local.observes) (TypingContext.ofConfiguration candidate) :=
  ContextLive.of_configuration_view (ConfigurationView.ofConfiguration candidate)
    (Configuration.live_of_async_subtype subtype guarded distinct valid sameTypes queues live.to_configuration)

/-- Journal context liveness survives pointwise asynchronous replacement
of validated scoped endpoints at equality payloads. -/
theorem ContextLive.of_scoped_async_subtypes [DecidableEq Label] {candidate expected : Types}
    (subtypes : ∀ role, Local.Async.AsyncSub Local.observes Local.observes
      (candidate.endpoints role) (expected.endpoints role))
    (validCandidate : ∀ role, (candidate.endpoints role).guarded ∧ (candidate.endpoints role).distinctLabels ∧
      Global.peersDistinct role (candidate.endpoints role))
    (validExpected : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (queues : candidate.queues = expected.queues)
    (live : ContextLive (subsort := Eq) (observe := Local.observes) (TypingContext.ofConfiguration expected)) :
    ContextLive (subsort := Eq) (observe := Local.observes) (TypingContext.ofConfiguration candidate) :=
  ContextLive.of_configuration_view (ConfigurationView.ofConfiguration candidate)
    (Configuration.live_of_async_subtypes subtypes validCandidate validExpected queues live.to_configuration)

end Mpst.Scoped.Async.Association
