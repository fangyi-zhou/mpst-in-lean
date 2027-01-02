import Mpst.Scoped.Async.Subtyping.PeerAlignment
import Mpst.Scoped.Async.Pruning.OutputPolicy

namespace Mpst.Scoped.Async

open Local.Async (Action Follows Path Refines)

variable {n : Nat} {Label SortName Control : Type}
variable {transition : EndpointTransition n Label SortName Control}
variable {observe : Local.Observe (Fin n) Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "ProductWaiting" => Configuration.waitingWith transition
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "Types" => Configuration n Label SortName

private abbrev Waiting : Types → Cfsm.Channel n → Prop :=
  fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender

private theorem received_message_prefix {run : ProductExec} {time : Nat}
    {channel : Cfsm.Channel n} {message : Label × List SortName}
    (fired : run.events time = some ⟨.receive, channel, message⟩) :
    Cfsm.channelMessages .receive channel (run.traceBefore time) ++ [message] <+:
      (run.states 0).queues channel ++ Cfsm.channelMessages .send channel (run.traceBefore time) := by
  have before := Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) (run.traceBefore_runs time) channel
  have head : (run.states time).queues channel = message :: (run.states (time + 1)).queues channel :=
    (Cfsm.Execution.event_step fired).2.2.1
  rw [head] at before
  exact ⟨_, by rw [before, List.append_assoc, List.singleton_append]⟩

private theorem receive_eq_of_observed_prefix {run reference : ProductExec}
    {tested time supply : Nat} {channel : Cfsm.Channel n} {first second : Label × List SortName}
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (receives : Cfsm.channelMessages .receive channel (run.traceBefore tested) ++ [second] <+:
      (reference.states 0).queues channel ++ Cfsm.channelMessages .send channel (reference.traceBefore time))
    (sends : Cfsm.channelMessages .send channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (reference.traceBefore supply)) :
    first = second := by
  let available := (reference.states 0).queues channel ++
    Cfsm.channelMessages .send channel (reference.traceBefore (max time supply))
  have sent : Cfsm.channelMessages .send channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (reference.traceBefore (max time supply)) :=
    sends.trans ((reference.traceBefore_prefix (Nat.le_max_right time supply)).filterMap _)
  have firstList : Cfsm.channelMessages .receive channel (run.traceBefore tested) ++ [first] <+: available := by
    have firstPart := received_message_prefix fired
    rw [initial] at firstPart
    exact firstPart.trans ((List.prefix_append_right_inj _).mpr sent)
  have secondList : Cfsm.channelMessages .receive channel (run.traceBefore tested) ++ [second] <+: available :=
    receives.trans ((List.prefix_append_right_inj _).mpr
      ((reference.traceBefore_prefix (Nat.le_max_left time supply)).filterMap _))
  rw [List.prefix_iff_eq_take] at firstList secondList
  simp only [List.length_append, List.length_singleton] at firstList secondList
  exact List.cons.inj (List.append_cancel_left (firstList.trans secondList.symm)) |>.1

private theorem receive_eq_of_common_send_prefix {run reference : ProductExec}
    {tested time supply : Nat} {channel : Cfsm.Channel n} {first second : Label × List SortName}
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (copied : reference.events time = some ⟨.receive, channel, second⟩)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (history : endpointTrace channel.receiver (run.traceBefore tested) =
      endpointTrace channel.receiver (reference.traceBefore time))
    (sends : Cfsm.channelMessages .send channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (reference.traceBefore supply)) :
    first = second := by
  have prior : Cfsm.channelMessages .receive channel (run.traceBefore tested) =
      Cfsm.channelMessages .receive channel (reference.traceBefore time) := by
    rw [← endpointMessages_endpointTrace .receive, ← endpointMessages_endpointTrace .receive]
    exact congrArg (endpointMessages .receive channel.sender) history
  exact receive_eq_of_observed_prefix fired initial (prior.symm ▸ received_message_prefix copied) sends

private theorem peer_eventually_acts {reference : ProductExec} {start : Nat}
    {event : Fifo} {next : Control}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (localMove : transition.onEvent event ((reference.states start).endpoints event.subject) next) :
    ∃ index, start ≤ index ∧ ∃ other, reference.events index = some other ∧ other.subject = event.subject := by
  obtain ⟨direction, channel, message⟩ := event
  cases direction with
  | send =>
    obtain ⟨after, enabled⟩ := Configuration.enabled_of_endpoint_step_with localMove (fun impossible => nomatch impossible)
    obtain ⟨later, bound, actual, fires, served⟩ := fair start _ after enabled
    exact ⟨later, bound, actual, fires, by simp [Cfsm.Event.subject, served.1, served.2.1]⟩
  | receive =>
    obtain ⟨later, bound, carried, fires⟩ := live.2 start channel ⟨_, _, next, localMove⟩
    exact ⟨later, bound, ⟨.receive, channel, carried⟩, fires, rfl⟩

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

private theorem reference_peer_has_next_with {run reference : ProductExec} {hole : Fin n}
    {actual : Fifo} {tested start : Nat}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameType : (reference.states 0).endpoints actual.subject = (run.states 0).endpoints actual.subject)
    (valid : observe.Unambiguous ((reference.states 0).endpoints actual.subject))
    (fires : run.events tested = some actual) (outside : actual.subject ≠ hole)
    (history : endpointTrace actual.subject (reference.traceBefore start) =
      endpointTrace actual.subject (run.traceBefore tested))
    (sends : ∃ supply, Cfsm.channelMessages .send actual.channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send actual.channel (reference.traceBefore supply)) :
    ∃ later, endpointTrace actual.subject (run.traceBefore (tested + 1)) =
      endpointTrace actual.subject (reference.traceBefore later) := by
  have same := endpoint_eq_of_same_trace_with functional steps sameType valid history
  have advances := (Cfsm.Execution.event_step fires).1
  have atStart := same.symm ▸ advances
  obtain ⟨later, bound, other, dispatches, active⟩ := peer_eventually_acts fair live atStart
  cases selection : reference.nextSelected (fun event => event.subject = actual.subject) start with
  | none => exact ((Cfsm.Execution.nextSelected_none_iff _ _ _).mp selection later bound other dispatches active).elim
  | some picked =>
    obtain ⟨index, event⟩ := picked
    obtain ⟨_, emitted, owner, _⟩ := Cfsm.Execution.nextSelected_spec selection
    have exactHistory := (endpointTrace_before_selected selection).trans history
    have expected := (endpointPath_step_with selection).2.1
    have ⟨direction, otherPeer⟩ := (steps.mpr expected).direction_peer functional (steps.mpr atStart)
    have key := Cfsm.Event.key_of_subject_peer direction owner otherPeer
    have channel : event.channel = actual.channel := congrArg Prod.snd key
    have sameActions : endpointAction event = endpointAction actual := by
      cases side : event.direction with
      | send =>
        exact copies index tested event actual emitted fires owner (owner.symm ▸ outside)
          (owner.symm ▸ exactHistory) side
      | receive =>
        have actualReceives := direction.symm.trans side
        have seenBefore : endpointTrace actual.channel.receiver (run.traceBefore tested) =
            endpointTrace actual.channel.receiver (reference.traceBefore index) := by
          simpa only [Cfsm.Event.subject, actualReceives] using exactHistory.symm
        obtain ⟨supply, sent⟩ := sends
        have first : run.events tested = some ⟨.receive, actual.channel, actual.message⟩ := by
          obtain ⟨dir, lane, payload⟩ := actual
          cases actualReceives
          exact fires
        have second : reference.events index = some ⟨.receive, actual.channel, event.message⟩ := by
          obtain ⟨dir, lane, payload⟩ := event
          cases side
          cases channel
          exact emitted
        have message := receive_eq_of_common_send_prefix first second initial seenBefore sent
        obtain ⟨firstDir, firstChannel, firstMessage⟩ := actual
        obtain ⟨secondDir, secondChannel, secondMessage⟩ := event
        cases direction
        cases channel
        cases message
        rfl
    refine ⟨index + 1, ?_⟩
    rw [Cfsm.Execution.traceBefore_succ run tested, Cfsm.Execution.traceBefore_succ reference index, fires, emitted,
      Option.toList_some, Option.toList_some, endpointTrace_append, endpointTrace_append, exactHistory]
    simp [endpointTrace, owner, sameActions]

/-- Reproduce the peers' finite histories once the reference supplies the
outputs sent from the hole up to that point. The hole's schedule may differ. -/
theorem peer_prefixes_of_copying_outputs_with {run reference : ProductExec} {hole : Fin n} (limit : Nat)
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (holeSends : ∀ channel : Cfsm.Channel n, channel.sender = hole →
      ∃ later, Cfsm.channelMessages .send channel (run.traceBefore limit) <+:
        Cfsm.channelMessages .send channel (reference.traceBefore later)) :
    ∃ time, ∀ role, role ≠ hole →
      endpointTrace role (run.traceBefore limit) <+: endpointTrace role (reference.traceBefore time) := by
  have reproduces (tested : Nat) (bounded : tested ≤ limit) :
      ∃ time, ∀ role, role ≠ hole →
        endpointTrace role (run.traceBefore tested) <+: endpointTrace role (reference.traceBefore time) := by
    induction tested with
    | zero => exact ⟨0, fun _ _ => List.nil_prefix⟩
    | succ tested ih =>
      obtain ⟨time, earlier⟩ := ih (Nat.le_of_succ_le bounded)
      cases fires : run.events tested with
      | none =>
        refine ⟨time, fun role outside => ?_⟩
        simpa only [Cfsm.Execution.traceBefore_succ, fires, Option.toList_none, List.append_nil]
          using earlier role outside
      | some event =>
        have idle (role : Fin n) (inactive : event.subject ≠ role) :
            endpointTrace role (run.traceBefore (tested + 1)) = endpointTrace role (run.traceBefore tested) := by
          rw [Cfsm.Execution.traceBefore_succ, fires, Option.toList_some, endpointTrace_append]
          simp [endpointTrace, inactive]
        by_cases atHole : event.subject = hole
        · exact ⟨time, fun role outside => idle role (fun same => outside (same.symm.trans atHole)) ▸ earlier role outside⟩
        · obtain ⟨extra, included⟩ := earlier event.subject atHole
          have known := endpointPath_prepend_traceBefore reference event.subject time
          rw [← included, Path.prepend_append] at known
          obtain ⟨start, _, matching, _⟩ := endpointPath_prefix_cut known
          have atStart : endpointTrace event.subject (reference.traceBefore start) =
              endpointTrace event.subject (run.traceBefore tested) := matching
          have enough : ∃ supply, Cfsm.channelMessages .send event.channel (run.traceBefore tested) <+:
              Cfsm.channelMessages .send event.channel (reference.traceBefore supply) := by
            by_cases sender : event.channel.sender = hole
            · obtain ⟨later, enough⟩ := holeSends event.channel sender
              exact ⟨later, ((run.traceBefore_prefix (Nat.le_of_succ_le bounded)).filterMap _).trans enough⟩
            · refine ⟨time, ?_⟩
              rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
              exact (earlier event.channel.sender sender).filterMap _
          obtain ⟨next, reproduced⟩ :=
            reference_peer_has_next_with functional steps fair live copies initial (sameTypes event.subject atHole)
              (valid event.subject atHole) fires atHole atStart enough
          refine ⟨max time next, fun role outside => ?_⟩
          by_cases active : role = event.subject
          · subst role
            rw [reproduced]
            exact (reference.traceBefore_prefix (Nat.le_max_right _ _)).filterMap _
          · rw [idle role (Ne.symm active)]
            exact (earlier role outside).trans ((reference.traceBefore_prefix (Nat.le_max_left _ _)).filterMap _)
  exact reproduces limit (Nat.le_refl limit)

/-- A receive at the hole has a unique signature once its local history
is fixed and the other participants copy output choices. Both executions
may take different interleavings and make different later hole choices. -/
theorem receive_at_same_history_with {run reference : ProductExec} {hole : Fin n} {channel : Cfsm.Channel n}
    {tested time : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (atHole : channel.receiver = hole)
    (history : endpointTrace hole (run.traceBefore tested) = endpointTrace hole (reference.traceBefore time))
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (copied : reference.events time = some ⟨.receive, channel, second⟩) : first = second := by
  have holeSends (other : Cfsm.Channel n) (sender : other.sender = hole) :
      ∃ later, Cfsm.channelMessages .send other (run.traceBefore tested) <+:
        Cfsm.channelMessages .send other (reference.traceBefore later) := by
    refine ⟨time, ?_⟩
    rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
    change endpointMessages .send other.receiver (endpointTrace other.sender (run.traceBefore tested)) <+:
      endpointMessages .send other.receiver (endpointTrace other.sender (reference.traceBefore time))
    have sameTrace := congrArg (endpointMessages .send other.receiver) (sender.symm ▸ history)
    rw [sameTrace]
    exact List.prefix_refl _
  obtain ⟨supply, earlier⟩ := peer_prefixes_of_copying_outputs_with functional steps tested fair live copies initial sameTypes valid holeSends
  have sender : channel.sender ≠ hole := fun equal => channel.distinct (equal.trans atHole.symm)
  have sends : Cfsm.channelMessages .send channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (reference.traceBefore supply) := by
    rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
    exact (earlier channel.sender sender).filterMap _
  exact receive_eq_of_common_send_prefix fired copied initial (atHole.symm ▸ history) sends

/-- Executions started from the same types and queues agree on the next
receive signature at any common hole history when they use the same
peer output policy. -/
theorem receive_at_same_history_of_common_peer_outputs_with
    {run reference : ProductExec} {hole : Fin n} {channel : Cfsm.Channel n}
    {paths : Fin n → Path Act} {tested time : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (usesRun : UsesPeerOutputsWith paths run hole) (usesReference : UsesPeerOutputsWith paths reference hole)
    (initial : reference.states 0 = run.states 0)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (atHole : channel.receiver = hole)
    (history : endpointTrace hole (run.traceBefore tested) = endpointTrace hole (reference.traceBefore time))
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (copied : reference.events time = some ⟨.receive, channel, second⟩) : first = second :=
  have sameTypes role (_ : role ≠ hole) := congrArg (fun config : Product => config.endpoints role) initial
  receive_at_same_history_with functional steps fair live (usesReference.copies functional steps usesRun sameTypes valid)
    (congrArg Configuration.queues initial.symm) sameTypes valid atHole history fired copied

/-- At a common replacement prefix, a reference that copies the other
participants' outputs and realizes the refinement must supply the same
next receive signature. Receives on other channels may be reordered. -/
theorem receive_eq_of_refined_prefix_with {run reference : ProductExec} {path tail : Path Act}
    {channel : Cfsm.Channel n} {tested : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run channel.receiver)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ channel.receiver →
      (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ channel.receiver → observe.Unambiguous ((reference.states 0).endpoints role))
    (related : Refines path (endpointPath reference channel.receiver 0))
    (earlier : path = Path.prepend (endpointTrace channel.receiver (run.traceBefore tested))
      (Path.cons ⟨.receive, channel.sender, second.1, second.2⟩ tail))
    (fired : run.events tested = some ⟨.receive, channel, first⟩) :
    first = second := by
  let hole := channel.receiver
  let trace := endpointTrace hole (run.traceBefore tested)
  have holeSends (other : Cfsm.Channel n) (atHole : other.sender = hole) :
      ∃ later, Cfsm.channelMessages .send other (run.traceBefore tested) <+:
        Cfsm.channelMessages .send other (reference.traceBefore later) := by
    have refines : Refines path (endpointPath reference other.sender 0) := atHole.symm ▸ related
    obtain ⟨later, supply⟩ := channel_messages_at_refined_prefix .send other earlier refines
    refine ⟨later, ?_⟩
    rw [← supply, ← endpointMessages_endpointTrace .send]
    change endpointMessages .send other.receiver (endpointTrace other.sender (run.traceBefore tested)) <+:
      endpointMessages .send other.receiver trace
    rw [atHole]
    exact List.prefix_refl _
  obtain ⟨supply, peers⟩ := peer_prefixes_of_copying_outputs_with functional steps tested fair live copies initial sameTypes valid holeSends
  have sends : Cfsm.channelMessages .send channel (run.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (reference.traceBefore supply) := by
    rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
    exact (peers channel.sender channel.distinct).filterMap _
  let next : Act := ⟨.receive, channel.sender, second.1, second.2⟩
  have longer : path = Path.prepend (trace ++ [next]) tail := by
    rw [Path.prepend_append, Path.prepend_cons, Path.prepend_nil]
    exact earlier
  obtain ⟨time, matchesPrefix⟩ := channel_messages_at_refined_prefix .receive channel longer related
  have prior : endpointMessages .receive channel.sender (trace ++ [next]) =
      Cfsm.channelMessages .receive channel (run.traceBefore tested) ++ [second] := by
    rw [← endpointMessages_endpointTrace .receive]
    simp [endpointMessages, next, trace, hole]
  have receives : Cfsm.channelMessages .receive channel (run.traceBefore tested) ++ [second] =
      Cfsm.channelMessages .receive channel (reference.traceBefore time) := prior.symm.trans matchesPrefix
  apply receive_eq_of_observed_prefix fired initial (time := time) (supply := supply) ?_ sends
  rw [receives, Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) (reference.traceBefore_runs time) channel]
  exact List.prefix_append _ _

/-- Peer output copying and a compatible refined path at the hole force
the reference to include every action already performed by the peers. -/
theorem peer_paths_extend_of_copying_outputs_with {run reference : ProductExec} {hole : Fin n} {path : Path Act}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (covers : path.Extends (endpointPath run hole 0))
    (related : Refines path (endpointPath reference hole 0)) :
    ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0) := by
  intro role outside
  apply endpointPath_extends_of_cofinal_traces
  intro limit
  have sent (channel : Cfsm.Channel n) (sender : channel.sender = hole) :
      ∃ later, Cfsm.channelMessages .send channel (run.traceBefore limit) <+:
        Cfsm.channelMessages .send channel (reference.traceBefore later) := by
    have extendsSender : path.Extends (endpointPath run channel.sender 0) := sender.symm ▸ covers
    have relatedSender : Refines path (endpointPath reference channel.sender 0) := sender.symm ▸ related
    obtain ⟨later, sendsEq⟩ := sends_at_extended_refinement channel extendsSender relatedSender limit
    exact ⟨later, sendsEq ▸ List.prefix_refl _⟩
  obtain ⟨later, observed⟩ := peer_prefixes_of_copying_outputs_with functional steps limit fair live copies initial sameTypes valid sent
  exact ⟨later, observed role outside⟩

/-- Once a live reference copies peer outputs, soundness for the paired
executions reduces to a single compatible refinement at the hole. -/
theorem live_of_refined_path_with_copied_outputs_with {run reference : ProductExec} {hole : Fin n} {path : Path Act}
    (fair : run.Fair) (referenceFair : reference.Fair)
    (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (maximal : Follows observe ((run.states 0).endpoints hole) path)
    (related : Refines path (endpointPath reference hole 0)) (covers : path.Extends (endpointPath run hole 0))
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows observe ((reference.states 0).endpoints role) (endpointPath reference role 0)) :
    run.Live Configuration.queues ProductWaiting := by
  have coversPeers := peer_paths_extend_of_copying_outputs_with functional steps referenceFair live copies initial
    (fun role outside => (sameTypes role outside).symm)
    (fun role outside => (sameTypes role outside) ▸ valid role) covers related
  exact live_of_compatible_reference_with functional steps fair live initial sameTypes maximal related covers coversPeers valid referenceMaximal

end Observed

theorem peer_prefixes_of_copying_outputs {run reference : Exec} {hole : Fin n} (limit : Nat)
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role))
    (holeSends : ∀ channel : Cfsm.Channel n, channel.sender = hole →
      ∃ later, Cfsm.channelMessages .send channel (run.traceBefore limit) <+:
        Cfsm.channelMessages .send channel (reference.traceBefore later)) :
    ∃ time, ∀ role, role ≠ hole →
      endpointTrace role (run.traceBefore limit) <+: endpointTrace role (reference.traceBefore time) :=
  peer_prefixes_of_copying_outputs_with Local.observes_functional Local.observes_step_iff
    limit fair live copies initial sameTypes (fun role outside => (valid role outside).observed) holeSends

theorem receive_at_same_history_of_common_peer_outputs
    {run reference : Exec} {hole : Fin n} {channel : Cfsm.Channel n}
    {paths : Fin n → Path Act} {tested time : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (usesRun : UsesPeerOutputs paths run hole) (usesReference : UsesPeerOutputs paths reference hole)
    (initial : reference.states 0 = run.states 0)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role))
    (atHole : channel.receiver = hole)
    (history : endpointTrace hole (run.traceBefore tested) = endpointTrace hole (reference.traceBefore time))
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (copied : reference.events time = some ⟨.receive, channel, second⟩) : first = second :=
  receive_at_same_history_of_common_peer_outputs_with Local.observes_functional Local.observes_step_iff
    fair live usesRun usesReference initial (fun role outside => (valid role outside).observed)
    atHole history fired copied

theorem receive_at_same_history {run reference : Exec} {hole : Fin n} {channel : Cfsm.Channel n}
    {tested time : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role))
    (atHole : channel.receiver = hole)
    (history : endpointTrace hole (run.traceBefore tested) = endpointTrace hole (reference.traceBefore time))
    (fired : run.events tested = some ⟨.receive, channel, first⟩)
    (copied : reference.events time = some ⟨.receive, channel, second⟩) : first = second :=
  receive_at_same_history_with Local.observes_functional Local.observes_step_iff
    fair live copies initial sameTypes (fun role outside => (valid role outside).observed) atHole history fired copied

theorem receive_eq_of_refined_prefix {run reference : Exec} {path tail : Path Act}
    {channel : Cfsm.Channel n} {tested : Nat} {first second : Label × List SortName}
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run channel.receiver)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ channel.receiver →
      (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ channel.receiver → Local.Unambiguous ((reference.states 0).endpoints role))
    (related : Refines path (endpointPath reference channel.receiver 0))
    (earlier : path = Path.prepend (endpointTrace channel.receiver (run.traceBefore tested))
      (Path.cons ⟨.receive, channel.sender, second.1, second.2⟩ tail))
    (fired : run.events tested = some ⟨.receive, channel, first⟩) :
    first = second :=
  receive_eq_of_refined_prefix_with Local.observes_functional Local.observes_step_iff
    fair live copies initial sameTypes (fun role outside => (valid role outside).observed) related earlier fired

theorem peer_paths_extend_of_copying_outputs {run reference : Exec} {hole : Fin n} {path : Path Act}
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role))
    (covers : path.Extends (endpointPath run hole 0))
    (related : Refines path (endpointPath reference hole 0)) :
    ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0) :=
  peer_paths_extend_of_copying_outputs_with Local.observes_functional Local.observes_step_iff
    fair live copies initial sameTypes (fun role outside => (valid role outside).observed) covers related

theorem live_of_refined_path_with_copied_outputs {run reference : Exec} {hole : Fin n} {path : Path Act}
    (fair : run.Fair) (referenceFair : reference.Fair)
    (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run hole)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (maximal : Follows Local.observes ((run.states 0).endpoints hole) path)
    (related : Refines path (endpointPath reference hole 0)) (covers : path.Extends (endpointPath run hole 0))
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows Local.observes ((reference.states 0).endpoints role) (endpointPath reference role 0)) :
    run.Live Configuration.queues Waiting :=
  live_of_refined_path_with_copied_outputs_with Local.observes_functional Local.observes_step_iff
    fair referenceFair live copies initial sameTypes maximal related covers (fun role => (valid role).observed)
    referenceMaximal

end Mpst.Scoped.Async
