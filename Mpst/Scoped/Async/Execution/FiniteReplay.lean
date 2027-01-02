import Mpst.Scoped.Async.Execution.FairReplay
import Mpst.Scoped.Async.Execution.MatchedPrefix

namespace Mpst.Scoped.Async

open Local.Async (Action Path Refines)

variable {n : Nat} {Label SortName Control : Type}
variable {transition : EndpointTransition n Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Buffers" => Cfsm.Queues n (Label × List SortName)
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "LocalMove" => EndpointTransition.onAction transition

private theorem split_at_endpoint_action (hole : Fin n) {trace : List Fifo}
    {skipped rest : List Act} {action : Act}
    (view : endpointTrace hole trace = skipped ++ action :: rest) :
    ∃ segment event suffix, trace = segment ++ event :: suffix ∧
      event.subject = hole ∧ endpointAction event = action ∧
      endpointTrace hole segment = skipped ∧ endpointTrace hole suffix = rest := by
  induction trace generalizing skipped with
  | nil =>
    cases skipped <;> cases view
  | cons next trace ih =>
    by_cases active : next.subject = hole
    · simp only [endpointTrace, List.filterMap_cons, active, ite_true] at view
      cases skipped with
      | nil =>
        obtain ⟨matchAction, after⟩ := List.cons.inj view
        exact ⟨[], next, trace, rfl, active, matchAction, rfl, after⟩
      | cons first passed =>
        obtain ⟨matchAction, remainder⟩ := List.cons.inj view
        obtain ⟨segment, event, suffix, rfl, actor, actionEq, before, after⟩ := ih remainder
        refine ⟨next :: segment, event, suffix, rfl, actor, actionEq, ?_, after⟩
        simp only [endpointTrace, List.filterMap_cons, active, ite_true, matchAction]
        exact congrArg (_ :: ·) before
    · simp only [endpointTrace, List.filterMap_cons, ite_eq_right active] at view
      obtain ⟨segment, event, suffix, rfl, actor, actionEq, before, after⟩ := ih view
      exact ⟨next :: segment, event, suffix, rfl, actor, actionEq, by
        simpa only [endpointTrace, List.filterMap_cons, ite_eq_right active] using before, after⟩

private theorem event_visible {hole : Fin n} {trace : List Fifo} {event : Fifo}
    (member : event ∈ trace) (active : event.subject = hole) :
    endpointAction event ∈ endpointTrace hole trace :=
  List.mem_filterMap.mpr ⟨event, member, by simp only [active, ite_true]⟩

private theorem move_matched_send {hole : Fin n} {segment suffix : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole) (sends : event.direction = .send)
    (run : Run Cfsm.QueueStep (segment ++ event :: suffix) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    Run Cfsm.QueueStep (event :: (segment ++ suffix)) before after := by
  apply Cfsm.QueueStep.move_send_earlier sends run
  intro other member direction channel
  have sameSubject : other.subject = hole := by
    simpa only [Cfsm.Event.subject, sends, direction, channel] using actor
  have can := legal _ (event_visible member sameSubject)
  have impossible : Direction.send = .receive ∨ event.channel.receiver ≠ event.channel.receiver := by
    simpa only [endpointAction, Action.CanOvertake, sends, direction, Async.peer, channel] using can
  rcases impossible with illegal | illegal
  · cases illegal
  · exact illegal rfl

private def actsAt (hole : Fin n) (event : Fifo) : Bool := decide (event.subject = hole)

private theorem defer_matched_inputs {hole : Fin n} {segment : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole) (reads : event.direction = .receive)
    (run : Run Cfsm.QueueStep (segment ++ [event]) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    Run Cfsm.QueueStep
      (segment.filter (fun step => !actsAt hole step) ++ [event] ++ segment.filter (actsAt hole)) before after := by
  apply Cfsm.QueueStep.defer_receives (actsAt hole) run
  · intro step belongs selected
    have actor : step.subject = hole := of_decide_eq_true selected
    have could : step.direction = .receive ∧ peer event ≠ peer step := by
      simpa only [endpointAction, Action.CanOvertake, reads] using legal _ (event_visible belongs actor)
    exact could.1
  · intro step belongs selected other later receives same
    have active : step.subject = hole := of_decide_eq_true selected
    have could : step.direction = .receive ∧ peer event ≠ peer step := by
      simpa only [endpointAction, Action.CanOvertake, reads] using legal _ (event_visible belongs active)
    have direction : step.direction = .receive := could.1
    rcases List.mem_append.mp later with kept | last
    · have otherActive : other.subject = hole := by
        simpa only [Cfsm.Event.subject, direction, receives, same] using active
      have survives := (List.mem_filter.mp kept).2
      simp [actsAt, otherActive] at survives
    · obtain rfl := List.mem_singleton.mp last
      exact could.2 (by simp only [Async.peer, reads, direction, same])

/-- Defer all actions of one participant when those actions are receives.
The other participants complete their original traces. The deferred
messages remain queued in their per-channel order. -/
theorem defer_endpoint_receives (hole : Fin n) {trace : List Fifo} {before final : Buffers}
    (run : Run Cfsm.QueueStep trace before final)
    (onlyInputs : ∀ action ∈ endpointTrace hole trace, action.direction = .receive) :
    ∃ retained buffers, Run Cfsm.QueueStep retained before buffers ∧ endpointTrace hole retained = [] ∧
      (∀ role, role ≠ hole → endpointTrace role retained = endpointTrace role trace) ∧
      ∀ channel : Cfsm.Channel n, buffers channel =
        (if channel.receiver = hole then endpointMessages .receive channel.sender (endpointTrace hole trace)
          else []) ++ final channel := by
  let retained := trace.filter fun event => !actsAt hole event
  let delayed := trace.filter (actsAt hole)
  have receives (event : Fifo) (member : event ∈ trace) (owner : event.subject = hole) :
      event.direction = .receive :=
    onlyInputs (endpointAction event) (event_visible member owner)
  have ordered : Run Cfsm.QueueStep (retained ++ delayed) before final := by
    have original : Run Cfsm.QueueStep (trace ++ []) before final := by
      simpa only [List.append_nil] using run
    have postponed := Cfsm.QueueStep.defer_receives (actsAt hole) original
      (fun event present picked => receives event present (of_decide_eq_true picked)) ?_
    · simpa only [retained, delayed, List.append_nil] using postponed
    · intro event present chosen other appears reading sameChannel
      have owner : event.subject = hole := of_decide_eq_true chosen
      have otherOwner : other.subject = hole := by
        simpa only [Cfsm.Event.subject, reading, sameChannel, receives event present owner] using owner
      rw [List.append_nil] at appears
      have enabled := (List.mem_filter.mp appears).2
      simp [actsAt, otherOwner] at enabled
  obtain ⟨buffers, keeps, delays⟩ := ordered.split_append retained
  refine ⟨retained, buffers, keeps, ?_, ?_, ?_⟩
  · exact endpointTrace_filter_of_constant _ _ _ false (fun event owner => by simp [actsAt, owner])
  · intro role outside
    exact endpointTrace_filter_of_constant _ _ _ true (fun event active => by simp [actsAt, active, outside])
  · intro channel
    have noSends : Cfsm.channelMessages .send channel delayed = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro message present
      obtain ⟨event, kept, sent⟩ := List.mem_filterMap.mp present
      obtain ⟨member, chosen⟩ := List.mem_filter.mp kept
      have direction := receives event member (of_decide_eq_true chosen)
      simp [direction] at sent
    have balance := Cfsm.queue_balance id (fun move => move) delays channel
    simp [noSends] at balance
    rw [balance, ← endpointMessages_endpointTrace .receive]
    have delayedTrace : endpointTrace channel.receiver delayed =
        if channel.receiver = hole then endpointTrace hole trace else [] := by
      by_cases owner : channel.receiver = hole
      · simp only [owner, ite_true]
        exact endpointTrace_filter_of_constant _ _ _ true (fun event active => by simp [actsAt, active])
      · simp only [ite_eq_right owner]
        exact endpointTrace_filter_of_constant _ _ _ false (fun event active => by simp [actsAt, active, owner])
    change endpointMessages .receive channel.sender (endpointTrace channel.receiver delayed) ++ final channel = _
    rw [delayedTrace]
    split <;> rfl

/-- Replay the peers' finite run with a different, idle receiver. The
peers reach the same endpoint states and the deferred receives remain
queued at the receiver, on top of any queues already in the residual. -/
theorem Configuration.replay_with_idle_receiver_with {hole : Fin n} {before after replacement : Product}
    {trace : List Fifo} (run : Run ProductStep trace before after)
    (onlyInputs : ∀ action ∈ endpointTrace hole trace, action.direction = .receive)
    (initialQueues : replacement.queues = before.queues)
    (samePeers : ∀ role, role ≠ hole → replacement.endpoints role = before.endpoints role) :
    ∃ kept residual, Run ProductStep kept replacement residual ∧
      residual.endpoints hole = replacement.endpoints hole ∧
      (∀ role, role ≠ hole → residual.endpoints role = after.endpoints role) ∧
      ∀ channel : Cfsm.Channel n, residual.queues channel =
        (if channel.receiver = hole then endpointMessages .receive channel.sender (endpointTrace hole trace)
          else []) ++ after.queues channel := by
  obtain ⟨retained, buffers, queueRun, noHole, peers, queued⟩ :=
    defer_endpoint_receives hole (Configuration.queue_run_with run) onlyInputs
  let controls (role : Fin n) :=
    if role = hole then replacement.endpoints hole else after.endpoints role
  let residual : Product := ⟨controls, buffers⟩
  refine ⟨retained, residual, ?_, by simp [residual, controls], fun role outside => by
    simp [residual, controls, outside], queued⟩
  apply Configuration.run_of_endpoint_runs_with (initialQueues.symm ▸ queueRun :
    Run Cfsm.QueueStep retained replacement.queues buffers)
  intro role
  by_cases active : role = hole
  · subst role
    rw [noHole]
    simpa [residual, controls] using (Run.empty : Run _ [] (replacement.endpoints hole) (replacement.endpoints hole))
  · rw [peers role active, samePeers role active]
    simpa [residual, controls, active] using Configuration.endpoint_run_with run role

theorem Configuration.replay_with_idle_receiver {hole : Fin n} {before after replacement : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after)
    (onlyInputs : ∀ action ∈ endpointTrace hole trace, action.direction = .receive)
    (initialQueues : replacement.queues = before.queues)
    (samePeers : ∀ role, role ≠ hole → replacement.endpoints role = before.endpoints role) :
    ∃ kept residual, Run Configuration.step kept replacement residual ∧
      residual.endpoints hole = replacement.endpoints hole ∧
      (∀ role, role ≠ hole → residual.endpoints role = after.endpoints role) ∧
      ∀ channel : Cfsm.Channel n, residual.queues channel =
        (if channel.receiver = hole then endpointMessages .receive channel.sender (endpointTrace hole trace)
          else []) ++ after.queues channel :=
  Configuration.replay_with_idle_receiver_with run onlyInputs initialQueues samePeers

/-- The indicated input, including its signature, occupies the head of
the queue into this participant. -/
def QueuedInput (hole : Fin n) (action : Act) (queues : Buffers) : Prop :=
  ∃ channel : Cfsm.Channel n, channel.sender = action.peer ∧ channel.receiver = hole ∧
    ∃ rest, queues channel = (action.label, action.sorts) :: rest

private theorem queued_head_of_receive_trace {hole : Fin n} {trace : List Fifo}
    {before after : Buffers} {action : Act} {actions : List Act}
    (run : Run Cfsm.QueueStep trace before after)
    (receives : ∀ event ∈ trace, event.subject = hole ∧ event.direction = .receive)
    (order : endpointTrace hole trace = action :: actions) : QueuedInput hole action before := by
  cases run with
  | empty => cases order
  | @cons event _ middle _ rest move _ =>
    obtain ⟨active, direction⟩ := receives event List.mem_cons_self
    have same : endpointAction event = action := by
      simp only [endpointTrace, List.filterMap_cons, active, ite_true] at order
      exact (List.cons.inj order).1
    have sender : event.channel.sender = action.peer := by
      simpa only [endpointAction, Async.peer, direction] using congrArg Action.peer same
    have to : event.channel.receiver = hole := by
      simpa only [Cfsm.Event.subject, direction] using active
    have head : before event.channel = event.message :: middle event.channel := by
      simpa only [direction] using move.1
    have message : event.message = (action.label, action.sorts) :=
      Prod.ext (congrArg Action.label same) (congrArg Action.sorts same)
    exact ⟨event.channel, sender, to, middle event.channel, message ▸ head⟩

private theorem expose_matched_action {hole : Fin n} {segment suffix : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole)
    (run : Run Cfsm.QueueStep (segment ++ event :: suffix) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    ∃ first remaining middle,
      Run Cfsm.QueueStep first before middle ∧ Run Cfsm.QueueStep remaining middle after ∧
      endpointTrace hole first = [endpointAction event] ∧
      endpointTrace hole remaining = endpointTrace hole segment ++ endpointTrace hole suffix ∧
      (∀ role, role ≠ hole → endpointTrace role (first ++ remaining) =
        endpointTrace role (segment ++ event :: suffix)) ∧
      ∀ prior rest, event.direction = .receive → endpointTrace hole segment = prior :: rest →
        QueuedInput hole prior middle := by
  have visits : endpointTrace hole [event] = [endpointAction event] := by
    simp [endpointTrace, actor]
  cases direction : event.direction with
  | send =>
    have reordered := move_matched_send actor direction run legal
    cases reordered with
    | cons sends later =>
      refine ⟨[event], segment ++ suffix, _, .cons sends .empty, later, visits, endpointTrace_append .., ?_, ?_⟩
      · intro role away
        have idle : event.subject ≠ role := actor ▸ Ne.symm away
        simp only [List.singleton_append, endpointTrace, List.filterMap_cons, List.filterMap_append, ite_eq_right idle]
      · intro _ _ impossible
        cases impossible
  | receive =>
    have ordered : Run Cfsm.QueueStep ((segment ++ [event]) ++ suffix) before after := by
      simpa only [List.append_assoc, List.singleton_append] using run
    obtain ⟨middle, preceding, rest⟩ := Run.split_append (segment ++ [event]) ordered
    let keeps := segment.filter (fun step => !actsAt hole step)
    let defers := segment.filter (actsAt hole)
    have reordered : Run Cfsm.QueueStep ((keeps ++ [event]) ++ defers) before middle :=
      defer_matched_inputs actor direction preceding legal
    obtain ⟨now, early, late⟩ := Run.split_append (keeps ++ [event]) reordered
    have deferredOrder : endpointTrace hole defers = endpointTrace hole segment :=
      endpointTrace_filter_of_constant _ _ _ true (fun step same => by simp [actsAt, same])
    refine ⟨keeps ++ [event], defers ++ suffix, now, early, late.append rest, ?_, ?_, ?_, ?_⟩
    · have idle : endpointTrace hole keeps = [] := endpointTrace_filter_of_constant _ _ _ false
        (fun step same => by simp [actsAt, same])
      simp only [endpointTrace_append, idle, visits, List.nil_append]
    · rw [endpointTrace_append, deferredOrder]
    · intro role away
      have visible : endpointTrace role keeps = endpointTrace role segment :=
        endpointTrace_filter_of_constant _ _ _ true (fun step same => by simp [actsAt, same, away])
      have delayed : endpointTrace role defers = [] :=
        endpointTrace_filter_of_constant _ _ _ false (fun step same => by simp [actsAt, same, away])
      have idle : endpointTrace role [event] = [] := by simp [endpointTrace, actor, Ne.symm away]
      rw [endpointTrace_append, endpointTrace_append, endpointTrace_append, visible, delayed, idle,
        List.nil_append, List.append_nil]
      simp only [endpointTrace, List.filterMap_append, List.filterMap_cons, actor, ite_eq_right (Ne.symm away)]

    · intro prior following _ firstInput
      apply queued_head_of_receive_trace late ?_ (deferredOrder.trans firstInput)
      intro step member
      obtain ⟨present, selected⟩ := List.mem_filter.mp member
      have atHole : step.subject = hole := of_decide_eq_true selected
      have allowed : step.direction = .receive ∧ peer event ≠ peer step := by
        simpa only [endpointAction, Action.CanOvertake, direction] using legal _ (event_visible present atHole)
      exact ⟨atHole, allowed.1⟩

/-- Replay the matched actions up to a cut, retaining the unmatched
actions in the remaining queue trace. The entire replay preserves the
other participants' traces and final buffers. -/
theorem exists_fifo_queue_cut_of_matches (hole : Fin n)
    {performed tested pending : List Act} {trace : List Fifo} {before after : Buffers}
    (run : Run Cfsm.QueueStep trace before after) (view : endpointTrace hole trace = tested)
    (matched : Local.Async.Refinement.MatchesPrefix performed tested pending) :
    ∃ first last middle, Run Cfsm.QueueStep first before middle ∧ Run Cfsm.QueueStep last middle after ∧
      endpointTrace hole first = performed ∧ endpointTrace hole last = pending ∧
      ∀ role, role ≠ hole → endpointTrace role (first ++ last) = endpointTrace role trace := by
  induction matched generalizing trace before with
  | empty tested => exact ⟨[], trace, before, .empty, run, rfl, view, fun _ _ => rfl⟩
  | advance action skipped later legal _ ih =>
    obtain ⟨segment, event, suffix, rfl, actor, actionEq, beforeOrder, afterOrder⟩ :=
      split_at_endpoint_action hole view
    have couldCross (prior : Act) (belongs : prior ∈ endpointTrace hole segment) :
        (endpointAction event).CanOvertake prior := by
      rw [actionEq]
      exact legal prior (beforeOrder ▸ belongs)
    obtain ⟨starts, remaining, _, early, rest, earlyOrder, restOrder, otherRoles, _⟩ :=
      expose_matched_action actor run couldCross
    rw [beforeOrder, afterOrder] at restOrder
    obtain ⟨first, last, cut, placed, pendingRun, firstOrder, pendingOrder, peersUnchanged⟩ := ih rest restOrder
    refine ⟨starts ++ first, last, cut, early.append placed, pendingRun, ?_, pendingOrder, ?_⟩
    · rw [endpointTrace_append, earlyOrder, firstOrder, actionEq]
      rfl
    · intro role away
      rw [List.append_assoc, endpointTrace_append, peersUnchanged role away, ← endpointTrace_append]
      exact otherRoles role away

/-- At the cut immediately after anticipating a receive, the first
overtaken input is still at the head of its original channel. -/
theorem exists_fifo_queue_cut_after_overtaking_input (hole : Fin n)
    {performed tested skipped later : List Act} {prior selected : Act}
    {trace : List Fifo} {before after : Buffers}
    (run : Run Cfsm.QueueStep trace before after) (view : endpointTrace hole trace = tested)
    (matched : Local.Async.Refinement.MatchesPrefix performed tested ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input) :
    ∃ first remaining middle, Run Cfsm.QueueStep first before middle ∧
      Run Cfsm.QueueStep remaining middle after ∧
      endpointTrace hole first = performed ++ [selected] ∧
      endpointTrace hole remaining = (prior :: skipped) ++ later ∧
      (∀ role, role ≠ hole → endpointTrace role (first ++ remaining) = endpointTrace role trace) ∧
      QueuedInput hole prior middle := by
  obtain ⟨first, rest, _, performedRun, future, frontOrder, restOrder, unchanged⟩ :=
    exists_fifo_queue_cut_of_matches hole run view matched
  obtain ⟨segment, event, suffix, rfl, actor, atAction, beforeOrder, afterOrder⟩ :=
    split_at_endpoint_action hole restOrder
  have mayCross (input : Act) (member : input ∈ endpointTrace hole segment) :
      (endpointAction event).CanOvertake input := by
    rw [atAction]
    exact legal input (beforeOrder ▸ member)
  obtain ⟨takes, remaining, cut, completes, suffixRun, taken, leftover, otherRoles, buffered⟩ :=
    expose_matched_action actor future mayCross
  have receives : event.direction = .receive := (congrArg Action.direction atAction).trans reads
  refine ⟨first ++ takes, remaining, cut, performedRun.append completes, suffixRun, ?_, ?_, ?_,
    buffered prior skipped receives beforeOrder⟩
  · rw [endpointTrace_append, frontOrder, taken, atAction]
  · rw [leftover, beforeOrder, afterOrder]
  · intro role outside
    rw [List.append_assoc, endpointTrace_append, otherRoles role outside, ← endpointTrace_append]
    exact unchanged role outside

/-- A finite SISO refinement can replay the queues of a finite execution.
The replacement has the refined action order, the other participants
retain their traces, and the final buffers agree. -/
theorem exists_fifo_queue_replay_of_refines (hole : Fin n) (desired : List Act)
    {trace : List Fifo} {before after : Buffers} (run : Run Cfsm.QueueStep trace before after)
    (related : Refines (Path.prepend desired .end) (Path.prepend (endpointTrace hole trace) .end)) :
    ∃ replay, Run Cfsm.QueueStep replay before after ∧ endpointTrace hole replay = desired ∧
      ∀ role, role ≠ hole → endpointTrace role replay = endpointTrace role trace := by
  obtain ⟨first, last, _, placed, remaining, firstOrder, lastOrder, peers⟩ :=
    exists_fifo_queue_cut_of_matches hole run rfl related.matches_finite
  refine ⟨first ++ last, placed.append remaining, ?_, peers⟩
  rw [endpointTrace_append, firstOrder, lastOrder, List.append_nil]

/-- Give a queue replay concrete endpoint controls up to its cut. Every
unchanged participant has a local continuation along the remaining
events of its reference trace. -/
theorem Configuration.realize_replay_cut_with {hole : Fin n} {trace first remaining : List Fifo}
    {before after replacement : Product}
    {buffers : Buffers} {candidateNext : Control}
    (reference : Run ProductStep trace before after)
    (early : Run Cfsm.QueueStep first replacement.queues buffers)
    (samePeers : ∀ role, role ≠ hole → before.endpoints role = replacement.endpoints role)
    (sameTraces : ∀ role, role ≠ hole →
      endpointTrace role (first ++ remaining) = endpointTrace role trace)
    (candidateRun : Run LocalMove
      (endpointTrace hole first) (replacement.endpoints hole) candidateNext) :
    ∃ cut : Product,
      Run ProductStep first replacement cut ∧ cut.endpoints hole = candidateNext ∧
      cut.queues = buffers ∧
      ∀ role, role ≠ hole → Run
        LocalMove
        (endpointTrace role remaining) (cut.endpoints role) (after.endpoints role) := by
  classical
  have controls (role : Fin n) :
      ∃ next, (role = hole → next = candidateNext) ∧
        Run LocalMove
          (endpointTrace role first) (replacement.endpoints role) next ∧
        (role ≠ hole → Run
          LocalMove
          (endpointTrace role remaining) next (after.endpoints role)) := by
    by_cases active : role = hole
    · subst role
      exact ⟨candidateNext, fun _ => rfl, candidateRun, fun absent => (absent rfl).elim⟩
    · have walk := Configuration.endpoint_run_with reference role
      rw [samePeers role active, ← sameTraces role active, endpointTrace_append] at walk
      obtain ⟨mid, front, rest⟩ := Run.split_append (endpointTrace role first) walk
      exact ⟨mid, fun same => (active same).elim, front, fun _ => rest⟩
  let cut : Product := ⟨fun role => (controls role).choose, buffers⟩
  exact ⟨cut, Configuration.run_of_endpoint_runs_with early (fun role => (controls role).choose_spec.2.1),
    (controls hole).choose_spec.1 rfl, rfl, fun role outside => (controls role).choose_spec.2.2 outside⟩
theorem Configuration.realize_replay_cut {hole : Fin n} {trace first remaining : List Fifo}
    {before after replacement : Configuration n Label SortName}
    {buffers : Buffers} {candidateNext : Endpoint n Label SortName}
    (reference : Run Configuration.step trace before after)
    (early : Run Cfsm.QueueStep first replacement.queues buffers)
    (samePeers : ∀ role, role ≠ hole → before.endpoints role = replacement.endpoints role)
    (sameTraces : ∀ role, role ≠ hole →
      endpointTrace role (first ++ remaining) = endpointTrace role trace)
    (candidateRun : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
      (endpointTrace hole first) (replacement.endpoints hole) candidateNext) :
    ∃ cut : Configuration n Label SortName,
      Run Configuration.step first replacement cut ∧ cut.endpoints hole = candidateNext ∧
      cut.queues = buffers ∧
      ∀ role, role ≠ hole → Run
        (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
        (endpointTrace role remaining) (cut.endpoints role) (after.endpoints role) :=
  Configuration.realize_replay_cut_with reference early samePeers sameTraces candidateRun


end Mpst.Scoped.Async
