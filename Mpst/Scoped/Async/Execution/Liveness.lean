import Mpst.Scoped.Async.Execution.Replay
import Mpst.Scoped.Async.Subtyping.ChannelOrder
import Mpst.Theory.Fifo.LivenessTransfer

namespace Mpst.Scoped.Async

open Local.Async (Action ChannelPrefix Follows Path Refines)

variable {n : Nat} {Label SortName State Control : Type}
variable {step : FifoEvent n Label SortName → State → State → Prop}
variable {transition : EndpointTransition n Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "LocalMove" => EndpointTransition.onAction transition
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "ProductWaiting" => Configuration.waitingWith transition
local notation "Key" => Direction × Fin n
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

/-- In a live configuration, the initial queue on a channel is a prefix of
what its receiver can consume in a finite local run. -/
theorem Configuration.queued_receive_prefix_with (guard : transition.SingleGuard) {state : Product}
    {waiting : Product → Cfsm.Channel n → Prop}
    (live : Cfsm.Live ProductStep Configuration.queues waiting state) (channel : Cfsm.Channel n) :
    ∃ (trace : List Act) (after : Control),
      Run LocalMove
        trace (state.endpoints channel.receiver) after ∧
      state.queues channel <+: endpointMessages .receive channel.sender trace := by
  obtain ⟨run, begins, fair⟩ := Configuration.exists_fair_with (transition := transition) guard state
  obtain ⟨time, receives⟩ := Cfsm.Execution.Drains.initial_queue_prefix
    (live run begins fair).1 (fun move => move.2.2) channel
  have endpointRun := Configuration.endpoint_run_with (run.traceBefore_runs time) channel.receiver
  rw [begins] at endpointRun receives
  refine ⟨_, _, endpointRun, ?_⟩
  have view : endpointMessages .receive channel.sender (endpointTrace channel.receiver (run.traceBefore time)) = _ :=
    endpointMessages_endpointTrace .receive channel _
  exact view.symm ▸ receives

theorem Configuration.queued_receive_prefix {state : Configuration n Label SortName}
    {waiting : Configuration n Label SortName → Cfsm.Channel n → Prop}
    (live : Cfsm.Live Configuration.step Configuration.queues waiting state) (channel : Cfsm.Channel n) :
    ∃ (trace : List Act) (after : Endpoint n Label SortName),
      Run (fun action => Local.Step action.direction action.peer action.label action.sorts)
        trace (state.endpoints channel.receiver) after ∧
      state.queues channel <+: endpointMessages .receive channel.sender trace :=
  Configuration.queued_receive_prefix_with (transition := Local.Step)
    (fun first second => Local.Step.direction_peer first second) live channel

/-- The sequence already consumed by a passive replacement, together with
what is still queued, must be a prefix of a receive sequence of the live
reference on each incoming channel. The reference can replay the peers
while leaving its own endpoint idle, then drain the buffered messages. -/
theorem Configuration.passive_receive_prefix_of_live_reference_with (guard : transition.SingleGuard)
    {before after reference : Product} {trace : List Fifo} {hole : Fin n}
    {waiting : Product → Cfsm.Channel n → Prop}
    (run : Run ProductStep trace before after)
    (onlyInputs : ∀ action ∈ endpointTrace hole trace, action.direction = .receive)
    (initialQueues : reference.queues = before.queues)
    (samePeers : ∀ role, role ≠ hole → reference.endpoints role = before.endpoints role)
    (live : Cfsm.Live ProductStep Configuration.queues waiting reference)
    (channel : Cfsm.Channel n) (receiver : channel.receiver = hole) :
    ∃ (tested : List Act) (residual : Control),
      Run LocalMove
        tested (reference.endpoints hole) residual ∧
      (endpointMessages .receive channel.sender (endpointTrace hole trace) ++ after.queues channel) <+:
        endpointMessages .receive channel.sender tested := by
  obtain ⟨_, cut, kept, atHole, _, queues⟩ :=
    Configuration.replay_with_idle_receiver_with run onlyInputs initialQueues samePeers
  have liveCut := Cfsm.Live.after_run (Configuration.persistent_with (transition := transition) guard) live kept
  obtain ⟨tested, residual, receives, covers⟩ := Configuration.queued_receive_prefix_with (transition := transition) guard liveCut channel
  rw [receiver, atHole] at receives
  have shape := queues channel
  rw [ite_eq_left receiver] at shape
  exact ⟨tested, residual, receives, shape ▸ covers⟩

theorem Configuration.passive_receive_prefix_of_live_reference
    {before after reference : Configuration n Label SortName} {trace : List Fifo} {hole : Fin n}
    {waiting : Configuration n Label SortName → Cfsm.Channel n → Prop}
    (run : Run Configuration.step trace before after)
    (onlyInputs : ∀ action ∈ endpointTrace hole trace, action.direction = .receive)
    (initialQueues : reference.queues = before.queues)
    (samePeers : ∀ role, role ≠ hole → reference.endpoints role = before.endpoints role)
    (live : Cfsm.Live Configuration.step Configuration.queues waiting reference)
    (channel : Cfsm.Channel n) (receiver : channel.receiver = hole) :
    ∃ (tested : List Act) (residual : Endpoint n Label SortName),
      Run (fun action => Local.Step action.direction action.peer action.label action.sorts)
        tested (reference.endpoints hole) residual ∧
      (endpointMessages .receive channel.sender (endpointTrace hole trace) ++ after.queues channel) <+:
        endpointMessages .receive channel.sender tested :=
  Configuration.passive_receive_prefix_of_live_reference_with (transition := Local.Step)
    (fun first second => Local.Step.direction_peer first second) run onlyInputs initialQueues samePeers live channel receiver

/-- When reference-compatible local runs of a passive replacement can
consume at most as many messages on a channel as it has already consumed
at a cut, no continuation from that cut can receive on the channel. -/
theorem Configuration.no_receive_from_cut_of_passive_bound
    {before cut reference : Configuration n Label SortName} {trace : List Fifo} {hole : Fin n}
    {waiting : Configuration n Label SortName → Cfsm.Channel n → Prop}
    (run : Run Configuration.step trace before cut)
    (passive : (before.endpoints hole).AllGuards (fun guard => guard.1 = .receive))
    (initialQueues : reference.queues = before.queues)
    (samePeers : ∀ role, role ≠ hole → reference.endpoints role = before.endpoints role)
    (live : Cfsm.Live Configuration.step Configuration.queues waiting reference)
    (channel : Cfsm.Channel n) (receiver : channel.receiver = hole)
    (bound : ∀ {performed : List Act} {next : Endpoint n Label SortName},
      Run (fun action => Local.Step action.direction action.peer action.label action.sorts)
        performed (before.endpoints hole) next →
      (∀ incoming : Cfsm.Channel n, incoming.receiver = hole →
        ∃ (tested : List Act) (residual : Endpoint n Label SortName),
          Run (fun action => Local.Step action.direction action.peer action.label action.sorts)
            tested (reference.endpoints hole) residual ∧
          endpointMessages .receive incoming.sender performed <+: endpointMessages .receive incoming.sender tested) →
      (endpointMessages .receive channel.sender performed).length ≤
        (Cfsm.channelMessages .receive channel trace).length)
    (continuation : Exec) (begins : continuation.states 0 = cut) (time : Nat)
    (message : Label × List SortName) :
    continuation.events time ≠ some ⟨.receive, channel, message⟩ := by
  intro emitted
  let extended := trace ++ continuation.traceBefore (time + 1)
  have whole : Run Configuration.step extended before (continuation.states (time + 1)) :=
    run.append (begins ▸ continuation.traceBefore_runs (time + 1))
  have inputs := Configuration.endpointTrace_allGuards whole hole passive
  have count : (endpointMessages .receive channel.sender (endpointTrace hole extended)).length ≤
      (Cfsm.channelMessages .receive channel trace).length := by
    apply bound (Configuration.endpoint_run whole hole)
    intro incoming atHole
    obtain ⟨tested, residual, testedRun, covers⟩ :=
      Configuration.passive_receive_prefix_of_live_reference whole inputs initialQueues samePeers live incoming atHole
    exact ⟨tested, residual, testedRun, (List.prefix_append _ _).trans covers⟩
  have view :
      endpointMessages .receive channel.sender (endpointTrace hole extended) =
        Cfsm.channelMessages .receive channel extended := by
    rw [← receiver]
    exact endpointMessages_endpointTrace .receive channel _
  rw [view] at count
  simp [extended, Cfsm.Execution.traceBefore_succ, emitted, Cfsm.channelMessages] at count
  omega

private def onChannel (key : Key) (action : Act) : Bool :=
  decide (action.direction = key.1 ∧ action.peer = key.2)

private theorem onChannel_true {key : Key} {action : Act} :
    onChannel key action = true ↔ action.OnChannel key := decide_eq_true_iff

private theorem channelPrefix_of_finite_segment (key : Key) (actions : List Act) (tail : Path Act) :
    ChannelPrefix key (Path.prepend actions tail) (actions.filter (onChannel key)) := by
  induction actions with
  | nil => exact .empty
  | cons head rest ih =>
    by_cases same : head.OnChannel key
    · have kept := onChannel_true.mpr same
      simpa only [Path.prepend_cons, List.filter_cons, kept, ite_true] using ChannelPrefix.take same ih
    · have skipped : onChannel key head = false := by
        cases selection : onChannel key head with
        | false => rfl
        | true => exact (same (onChannel_true.mp selection)).elim
      simpa only [Path.prepend_cons, List.filter_cons, skipped, Bool.false_eq_true, ite_false] using
        ChannelPrefix.skip same ih

private theorem finite_segment_of_channelPrefix {key : Key} {trace : List Act} {path : Path Act}
    (recorded : ChannelPrefix key path trace) :
    ∃ actions tail, path = Path.prepend actions tail ∧ actions.filter (onChannel key) = trace := by
  induction recorded with
  | empty => exact ⟨[], _, rfl, rfl⟩
  | @take rest trace head same _ ih =>
    obtain ⟨actions, tail, rfl, exactFilter⟩ := ih
    refine ⟨head :: actions, tail, rfl, ?_⟩
    simp only [List.filter_cons, onChannel_true.mpr same, ite_true, exactFilter]
  | @skip rest trace head other _ ih =>
    obtain ⟨actions, tail, rfl, exactFilter⟩ := ih
    refine ⟨head :: actions, tail, rfl, ?_⟩
    have skipped : onChannel key head = false := by
      cases selection : onChannel key head with
      | false => rfl
      | true => exact (other (onChannel_true.mp selection)).elim
    simp only [List.filter_cons, skipped, Bool.false_eq_true, ite_false, exactFilter]

private theorem filtered_signatures_eq_endpointMessages (key : Key) (trace : List Act) :
    (trace.filter (onChannel key)).map (fun action => (action.label, action.sorts)) =
      endpointMessages key.1 key.2 trace := by
  induction trace with
  | nil => rfl
  | cons first rest ih =>
    simp only [endpointMessages] at ih
    simp only [onChannel, List.filter_cons, decide_eq_true_eq, endpointMessages, List.filterMap_cons]
    split <;> simp [ih]

private def subjectOf (direction : Direction) (channel : Cfsm.Channel n) : Fin n :=
  if direction = .send then channel.sender else channel.receiver

private def peerOf (direction : Direction) (channel : Cfsm.Channel n) : Fin n :=
  if direction = .send then channel.receiver else channel.sender

private theorem channelMessages_from_endpointTrace (run : Cfsm.Execution step) (direction : Direction)
    (channel : Cfsm.Channel n) (time : Nat) :
    Cfsm.channelMessages direction channel (run.traceBefore time) =
      ((endpointTrace (subjectOf direction channel) (run.traceBefore time)).filter
        (onChannel (direction, peerOf direction channel))).map (fun action => (action.label, action.sorts)) := by
  rw [filtered_signatures_eq_endpointMessages]
  exact (endpointMessages_endpointTrace direction channel (run.traceBefore time)).symm

private theorem channel_prefix_cut {run : Cfsm.Execution step} {direction : Direction} {channel : Cfsm.Channel n}
    {actions : List Act}
    (recorded : ChannelPrefix (direction, peerOf direction channel)
      (endpointPath run (subjectOf direction channel) 0) actions) :
    ∃ later, actions.map (fun action => (action.label, action.sorts)) =
      Cfsm.channelMessages direction channel (run.traceBefore later) := by
  obtain ⟨tested, tail, seen, exactFilter⟩ := finite_segment_of_channelPrefix recorded
  obtain ⟨later, _, projected, _⟩ := endpointPath_prefix_cut seen
  have atCut : endpointTrace (subjectOf direction channel) (run.traceBefore later) = tested := projected
  refine ⟨later, ?_⟩
  rw [channelMessages_from_endpointTrace, atCut, exactFilter]

/-- Every finite prefix of the refined path has its channel messages
represented at a finite cut of the reference execution. -/
theorem channel_messages_at_refined_prefix {reference : Cfsm.Execution step} {path tail : Path Act}
    {actions : List Act} (direction : Direction) (channel : Cfsm.Channel n)
    (exposed : path = Path.prepend actions tail)
    (related : Refines path (endpointPath reference (if direction = .send then channel.sender else channel.receiver) 0)) :
    ∃ later, endpointMessages direction (if direction = .send then channel.receiver else channel.sender) actions =
      Cfsm.channelMessages direction channel (reference.traceBefore later) := by
  let key := (direction, peerOf direction channel)
  have recorded : ChannelPrefix key path (actions.filter (onChannel key)) :=
    exposed.symm ▸ channelPrefix_of_finite_segment key actions tail
  obtain ⟨later, represented⟩ := channel_prefix_cut (channel := channel) (related.channel_prefix_forward recorded)
  exact ⟨later, (filtered_signatures_eq_endpointMessages key actions).symm.trans represented⟩

private theorem exact_channel_messages {run reference : Cfsm.Execution step} {direction : Direction} {channel : Cfsm.Channel n}
    (time : Nat)
    (includes : ∀ trace, ChannelPrefix (direction, peerOf direction channel)
      (endpointPath run (subjectOf direction channel) 0) trace →
      ChannelPrefix (direction, peerOf direction channel)
        (endpointPath reference (subjectOf direction channel) 0) trace) :
    ∃ later, Cfsm.channelMessages direction channel (run.traceBefore time) =
      Cfsm.channelMessages direction channel (reference.traceBefore later) := by
  let key := (direction, peerOf direction channel)
  let role := subjectOf direction channel
  let actions := endpointTrace role (run.traceBefore time)
  have followed : ChannelPrefix key (endpointPath run role 0) (actions.filter (onChannel key)) :=
    (endpointPath_prepend_traceBefore run role time).symm ▸ channelPrefix_of_finite_segment key actions _
  obtain ⟨later, represented⟩ := channel_prefix_cut (channel := channel) (includes _ followed)
  refine ⟨later, ?_⟩
  rw [channelMessages_from_endpointTrace]
  exact represented

/-- A finite reference prefix of sends on a channel is reproduced by a
finite prefix of the refined sender's execution. -/
theorem sends_at_refined_endpoint {run reference : Cfsm.Execution step} (channel : Cfsm.Channel n)
    (related : Refines (endpointPath run channel.sender 0) (endpointPath reference channel.sender 0)) (time : Nat) :
    ∃ later, Cfsm.channelMessages .send channel (reference.traceBefore time) =
      Cfsm.channelMessages .send channel (run.traceBefore later) :=
  exact_channel_messages time (fun _ => related.channel_prefix_iff.mpr)

private theorem channelPrefix_of_extension {key : Key} {short complete : Path Act} {actions : List Act}
    (observed : ChannelPrefix key short actions) (covers : complete.Extends short) :
    ChannelPrefix key complete actions := by
  induction observed generalizing complete with
  | empty => exact .empty
  | @take rest trace action active _ ih =>
    have first := covers 0 action rfl
    have suffix : complete.tail.Extends rest := fun index next present => covers (index + 1) next present
    rw [Path.eq_cons first]
    exact .take active (ih suffix)
  | @skip rest trace action idle _ ih =>
    have first := covers 0 action rfl
    have suffix : complete.tail.Extends rest := fun index next present => covers (index + 1) next present
    rw [Path.eq_cons first]
    exact .skip idle (ih suffix)

/-- Sends already produced by a possibly incomplete execution appear
in the reference when its executed path has a refinement extending
that incomplete path. -/
theorem sends_at_extended_refinement {run reference : Cfsm.Execution step} {path : Path Act} (channel : Cfsm.Channel n)
    (covers : path.Extends (endpointPath run channel.sender 0))
    (related : Refines path (endpointPath reference channel.sender 0)) (time : Nat) :
    ∃ later, Cfsm.channelMessages .send channel (run.traceBefore time) =
      Cfsm.channelMessages .send channel (reference.traceBefore later) :=
  exact_channel_messages time (fun _ observed => related.channel_prefix_forward (channelPrefix_of_extension observed covers))

private theorem exact_channel_count {run reference : Cfsm.Execution step} {direction : Direction} {channel : Cfsm.Channel n}
    (time : Nat)
    (includes : ∀ trace, ChannelPrefix (direction, peerOf direction channel)
      (endpointPath run (subjectOf direction channel) 0) trace →
      ChannelPrefix (direction, peerOf direction channel)
        (endpointPath reference (subjectOf direction channel) 0) trace) :
    ∃ later, run.channelCount direction channel time = reference.channelCount direction channel later := by
  obtain ⟨later, messages⟩ := exact_channel_messages time includes
  exact ⟨later, congrArg List.length messages⟩

/-- If the hole's full paths refine and the other roles have the same full
paths, every finite count of sends and receives occurs in both executions. -/
theorem cofinal_channel_counts_of_aligned_paths {run reference : Cfsm.Execution step} {hole : Fin n}
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0) :
    (∀ direction channel time, ∃ later, run.channelCount direction channel time =
      reference.channelCount direction channel later) ∧
    (∀ direction channel time, ∃ later, reference.channelCount direction channel time =
      run.channelCount direction channel later) := by
  have samePrefixes (direction : Direction) (channel : Cfsm.Channel n) (trace : List Act) :
      ChannelPrefix (direction, peerOf direction channel) (endpointPath run (subjectOf direction channel) 0) trace ↔
        ChannelPrefix (direction, peerOf direction channel)
          (endpointPath reference (subjectOf direction channel) 0) trace := by
    by_cases atHole : subjectOf direction channel = hole
    · rw [atHole]
      exact related.channel_prefix_iff
    · rw [otherPaths _ atHole]
  exact ⟨fun direction channel time => exact_channel_count time (fun trace => (samePrefixes direction channel trace).mp),
    fun direction channel time => exact_channel_count time (fun trace => (samePrefixes direction channel trace).mpr)⟩

/-- Queued-head progress needs only the aligned local paths and the same
initial queues. The executions may send and receive at different times. -/
theorem drains_of_aligned_paths_with {run reference : ProductExec} {hole : Fin n}
    (drains : reference.Drains Configuration.queues)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0) :
    run.Drains Configuration.queues := by
  obtain ⟨forward, backward⟩ := cofinal_channel_counts_of_aligned_paths related otherPaths
  apply drains.of_cofinal_counts (fun step => step.2.2) (fun step => step.2.2)
  · intro channel
    rw [initial]
    exact Nat.le_refl _
  · intro channel time
    obtain ⟨later, count⟩ := forward .send channel time
    exact ⟨later, Nat.le_of_eq count⟩
  · intro channel time
    obtain ⟨later, count⟩ := backward .receive channel time
    exact ⟨later, Nat.le_of_eq count⟩

/-- Queued-head progress needs only the aligned local paths and the same
initial queues. The executions may send and receive at different times. -/
theorem drains_of_aligned_paths {run reference : Exec} {hole : Fin n}
    (drains : reference.Drains Configuration.queues)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0) :
    run.Drains Configuration.queues :=
  drains_of_aligned_paths_with drains initial related otherPaths

/-- At an exposed input, a maximal executed path must eventually take a
receive on that channel. -/
theorem receives_of_maximal_path_with {observe : Local.Observe (Fin n) Label SortName Control}
    (functional : observe.Functional)
    (steps : ∀ {direction other label sorts start finish},
      Local.ObservedStep observe direction other label sorts start finish ↔ transition direction other label sorts start finish)
    {run : ProductExec} {channel : Cfsm.Channel n} {time : Nat}
    (waiting : ProductWaiting (run.states time) channel)
    (follows : Follows observe ((run.states time).endpoints channel.receiver)
      (endpointPath run channel.receiver time)) :
    ∃ later, time ≤ later ∧ ∃ message, run.events later = some ⟨.receive, channel, message⟩ := by
  obtain ⟨label, sorts, _, ready⟩ := waiting
  cases selected : run.nextSelected (fun event => event.subject = channel.receiver) time with
  | none =>
    have ended := endpointPath_ended_iff.mpr selected
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, stop⟩ | ⟨action, next, head, _⟩
    · obtain ⟨_, visible, moves⟩ := steps.mpr ready
      rw [functional visible stop] at moves
      cases moves
    · rw [ended] at head
      cases head
  | some found =>
    obtain ⟨later, actual⟩ := found
    obtain ⟨bound, fires, atReceiver, _⟩ := Cfsm.Execution.nextSelected_spec selected
    have ⟨_, moved, _⟩ := endpointPath_step_with selected
    have ⟨direction, sender⟩ := (steps.mpr moved).direction_peer functional (steps.mpr ready)
    let requested : Fifo := ⟨.receive, channel, actual.message⟩
    have sameKey := Cfsm.Event.key_of_subject_peer (second := requested) direction atReceiver sender
    have sameChannel : actual.channel = channel := congrArg Prod.snd sameKey
    obtain ⟨side, actualChannel, message⟩ := actual
    change side = .receive at direction
    change actualChannel = channel at sameChannel
    subst side actualChannel
    exact ⟨later, bound, message, fires⟩

/-- At an exposed input, a maximal executed path must eventually take a
receive on that channel. -/
theorem receives_of_maximal_path {run : Exec} {channel : Cfsm.Channel n} {time : Nat}
    (waiting : Local.Ready ((run.states time).endpoints channel.receiver) .receive channel.sender)
    (follows : Follows Local.observes ((run.states time).endpoints channel.receiver)
      (endpointPath run channel.receiver time)) :
    ∃ later, time ≤ later ∧ ∃ message, run.events later = some ⟨.receive, channel, message⟩ :=
  receives_of_maximal_path_with Local.observes_functional Local.observes_step_iff waiting follows

/-- With maximal replacement paths, an aligned live reference execution
transfers both obligations of FIFO liveness. -/
theorem live_of_aligned_paths_with {observe : Local.Observe (Fin n) Label SortName Control}
    (functional : observe.Functional)
    (steps : ∀ {direction other label sorts start finish},
      Local.ObservedStep observe direction other label sorts start finish ↔ transition direction other label sorts start finish)
    {run reference : ProductExec} {hole : Fin n}
    (live : reference.Live Configuration.queues
      ProductWaiting)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0)
    (maximal : ∀ time role,
      Follows observe ((run.states time).endpoints role) (endpointPath run role time)) :
    run.Live Configuration.queues ProductWaiting :=
  ⟨drains_of_aligned_paths_with live.1 initial related otherPaths,
    fun time channel waiting => receives_of_maximal_path_with functional steps waiting (maximal time channel.receiver)⟩

/-- With maximal replacement paths, an aligned live reference execution
transfers both obligations of FIFO liveness. -/
theorem live_of_aligned_paths {run reference : Exec} {hole : Fin n}
    (live : reference.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender))
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0)
    (maximal : ∀ time role,
      Follows Local.observes ((run.states time).endpoints role) (endpointPath run role time)) :
    run.Live Configuration.queues (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) :=
  live_of_aligned_paths_with Local.observes_functional Local.observes_step_iff live initial related otherPaths maximal

section Observed

variable {observe : Local.Observe (Fin n) Label SortName Control}
variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

/-- Unambiguous endpoints with the same initial type and local trace
reach the same continuation independently of the interleaving. -/
theorem endpoint_eq_of_same_trace_with {run reference : ProductExec} {role : Fin n} {time tested : Nat}
    (initial : (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (valid : observe.Unambiguous ((run.states 0).endpoints role))
    (traceEq : endpointTrace role (run.traceBefore time) = endpointTrace role (reference.traceBefore tested)) :
    (run.states time).endpoints role = (reference.states tested).endpoints role := by
  have first := Configuration.endpoint_run_with (run.traceBefore_runs time) role
  have second := Configuration.endpoint_run_with (reference.traceBefore_runs tested) role
  rw [← initial, ← traceEq] at second
  clear initial traceEq
  generalize endpointTrace role (run.traceBefore time) = actions at first second
  generalize (run.states 0).endpoints role = source at first second valid
  generalize (run.states time).endpoints role = result at first ⊢
  generalize (reference.states tested).endpoints role = checked at second ⊢
  induction first generalizing checked with
  | empty => cases second; rfl
  | cons moved _ ih =>
    cases second with
    | cons other rest =>
      obtain rfl := valid.step_unique functional (steps.mpr moved) (steps.mpr other)
      exact ih (valid.step (steps.mpr moved)) checked rest

private theorem observed_run_target_unique_with {actions : List Act}
    {before observed actual : Control}
    (guide : Local.Async.FollowTrace observe actions before observed)
    (valid : observe.Unambiguous before)
    (run : Run LocalMove
      actions before actual) : observed = actual := by
  induction guide generalizing actual with
  | empty =>
    cases run
    rfl
  | cons visible _ ih =>
    cases run with
    | cons moved rest =>
      obtain rfl := valid.step_unique functional visible (steps.mpr moved)
      exact ih (valid.step (steps.mpr moved)) rest

/-- A maximal executed path at the initial state remains maximal at each
later cut when endpoint transitions are unambiguous. -/
theorem endpointPath_follows_at_cut_with (run : ProductExec) (role : Fin n) (time : Nat)
    (valid : observe.Unambiguous ((run.states 0).endpoints role))
    (follows : Follows observe ((run.states 0).endpoints role) (endpointPath run role 0)) :
    Follows observe ((run.states time).endpoints role) (endpointPath run role time) := by
  have projected := endpointPath_prepend_traceBefore run role time
  obtain ⟨_, observed, suffix⟩ := Follows.split_prefix (projected ▸ follows)
  have same := observed_run_target_unique_with functional steps observed valid (Configuration.endpoint_run_with (run.traceBefore_runs time) role)
  exact same ▸ suffix

/-- In an aligned replacement the reference supplies maximal paths for
the unchanged peers. Only the replacement's initial path needs its own
maximality proof. -/
theorem live_of_aligned_initial_paths_with {run reference : ProductExec} {hole : Fin n}
    (live : reference.Live Configuration.queues
      ProductWaiting)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0)
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows observe ((reference.states 0).endpoints role) (endpointPath reference role 0))
    (replacementMaximal : Follows observe ((run.states 0).endpoints hole) (endpointPath run hole 0)) :
    run.Live Configuration.queues ProductWaiting := by
  apply live_of_aligned_paths_with functional steps live initial related otherPaths
  intro time role
  apply endpointPath_follows_at_cut_with functional steps run role time (valid role)
  by_cases here : role = hole
  · subst role
    exact replacementMaximal
  · rw [sameTypes role here, otherPaths role here]
    exact referenceMaximal role here
end Observed

theorem endpoint_eq_of_same_trace {run reference : Exec} {role : Fin n} {time tested : Nat}
    (initial : (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (valid : Local.Unambiguous ((run.states 0).endpoints role))
    (traceEq : endpointTrace role (run.traceBefore time) = endpointTrace role (reference.traceBefore tested)) :
    (run.states time).endpoints role = (reference.states tested).endpoints role :=
  endpoint_eq_of_same_trace_with Local.observes_functional Local.observes_step_iff initial valid.observed traceEq

theorem endpointPath_follows_at_cut (run : Exec) (role : Fin n) (time : Nat)
    (valid : Local.Unambiguous ((run.states 0).endpoints role))
    (follows : Follows Local.observes ((run.states 0).endpoints role) (endpointPath run role 0)) :
    Follows Local.observes ((run.states time).endpoints role) (endpointPath run role time) :=
  endpointPath_follows_at_cut_with Local.observes_functional Local.observes_step_iff run role time valid.observed follows

theorem live_of_aligned_initial_paths {run reference : Exec} {hole : Fin n}
    (live : reference.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender))
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (otherPaths : ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0)
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows Local.observes ((reference.states 0).endpoints role) (endpointPath reference role 0))
    (replacementMaximal : Follows Local.observes ((run.states 0).endpoints hole) (endpointPath run hole 0)) :
    run.Live Configuration.queues (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) :=
  live_of_aligned_initial_paths_with Local.observes_functional Local.observes_step_iff live initial sameTypes related
    otherPaths (fun role => (valid role).observed) referenceMaximal replacementMaximal

end Mpst.Scoped.Async
