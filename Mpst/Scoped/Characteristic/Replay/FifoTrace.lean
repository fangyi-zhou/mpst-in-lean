import Mpst.Scoped.Characteristic.Replay.FifoRounds

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName
local notation "Comm" => Communication (Fin n) Label SortName
local notation "Act" => Scoped.Local.Async.Action (Fin n) Label SortName
local notation "LocalAct" => LocalAction (Fin n) Label SortName

/-- Interpret a SISO action as a local transition label. -/
def LocalAction.ofAsyncAction (action : Act) : LocalAct :=
  (action.direction, action.peer, action.label, action.sorts)

theorem LocalAction.map_ofAsyncAction_toAsyncAction (trace : List Act) :
    (trace.map LocalAction.ofAsyncAction).map LocalAction.toAsyncAction = trace := by
  induction trace with
  | nil => rfl
  | cons action rest ih => simp [LocalAction.ofAsyncAction, LocalAction.toAsyncAction, ih]

theorem local_run_of_followTrace {source target : L} {trace : List Act}
    (walk : Scoped.Local.Async.FollowTrace Scoped.Local.observes trace source target) :
    Run localStep (trace.map LocalAction.ofAsyncAction) source target := by
  induction walk with
  | empty => exact .empty
  | cons first _ ih => exact .cons (Scoped.Local.observes_step_iff.mp first) ih

private theorem local_run_of_endpoint_trace {source target : L} {trace : List Act}
    (run : Run (fun action => Scoped.Local.Step action.direction action.peer action.label action.sorts)
      trace source target) : Run localStep (trace.map LocalAction.ofAsyncAction) source target := by
  induction run with
  | empty => exact .empty
  | cons first _ ih => exact .cons first ih

/-- A finite network run reads only a prefix of the tester's sends on
each FIFO from the hole to a characteristic peer. -/
theorem characteristic_fifo_receives_from_linear {tested : List LocalAct} {before after : Types}
    {trace : List Fifo} (channel : Cfsm.Channel n)
    (peers : CharacteristicPeers channel.sender (linearEndpoint tested) before.endpoints)
    (distinct : ∀ action ∈ tested, channel.sender ≠ action.2.1)
    (run : Run Async.Configuration.step trace before after) :
    Cfsm.channelMessages .receive channel trace <+:
      Async.endpointMessages .send channel.receiver (tested.map LocalAction.toAsyncAction) := by
  have projected := peers channel.receiver channel.distinct.symm
  rw [characteristicEndpoint, ite_eq_right channel.distinct.symm] at projected
  have localRun := local_run_of_endpoint_trace (Async.Configuration.endpoint_run run channel.receiver)
  have prefixTrace := characteristicPeer_receive_prefix_of_linear channel.distinct.symm distinct projected localRun
  rw [LocalAction.map_ofAsyncAction_toAsyncAction] at prefixTrace
  have view : Async.endpointMessages .receive channel.sender (Async.endpointTrace channel.receiver trace) = _ :=
    Async.endpointMessages_endpointTrace .receive channel trace
  rwa [view] at prefixTrace

/-- A send sequence outside the tester's per-channel prefix makes it
impossible for any continuation to drain its buffers. -/
theorem characteristic_fifo_no_draining_of_bad_send_prefix {tested : List LocalAct}
    {before cut : Types} {trace : List Fifo} (channel : Cfsm.Channel n)
    (peers : CharacteristicPeers channel.sender (linearEndpoint tested) before.endpoints)
    (distinct : ∀ action ∈ tested, channel.sender ≠ action.2.1)
    (run : Run Async.Configuration.step trace before cut)
    (wrong : ¬ (before.queues channel ++ Cfsm.channelMessages .send channel trace) <+:
      Async.endpointMessages .send channel.receiver (tested.map LocalAction.toAsyncAction))
    (continuation : Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)))
    (begins : continuation.states 0 = cut) : ¬ continuation.Drains Async.Configuration.queues := by
  intro drains
  obtain ⟨time, sent⟩ := drains.sent_prefix_of_run (fun move => move.2.2) run begins channel
  have whole := run.append (begins ▸ continuation.traceBefore_runs time)
  exact wrong (sent.trans (characteristic_fifo_receives_from_linear channel peers distinct whole))

/-- After a matched prefix ending in input anticipation, replay can
stop with the first overtaken input still queued at the hole. -/
theorem characteristic_fifo_overtaken_input_queued {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends} {tested performed : List LocalAct}
    {prior selected : Act} {skipped later : List Act}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep (performed ++ [LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input) :
    ∃ (trace : List Fifo) (cut : Types),
      Run Async.Configuration.step trace (.initial endpoints) cut ∧
      cut.endpoints hole = candidateNext ∧ Async.QueuedInput hole prior cut.queues := by
  have replay (trace : List Fifo) (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues Cfsm.emptyQueues)
      (view : Async.endpointTrace hole trace = tested.map LocalAction.toAsyncAction) :
      ∃ first remaining buffers, Run Cfsm.QueueStep first Cfsm.emptyQueues buffers ∧
        Run Cfsm.QueueStep remaining buffers Cfsm.emptyQueues ∧
        Async.endpointTrace hole first = (performed ++ [LocalAction.ofAsyncAction selected]).map LocalAction.toAsyncAction ∧
        Async.endpointTrace hole remaining = (prior :: skipped) ++ later ∧
        (∀ role, role ≠ hole →
          Async.endpointTrace role (first ++ remaining) = Async.endpointTrace role trace) ∧
        Async.QueuedInput hole prior buffers := by
    simpa only [List.map_append, List.map_cons, List.map_nil, LocalAction.ofAsyncAction, LocalAction.toAsyncAction] using
      Async.exists_fifo_queue_cut_after_overtaking_input hole run view matched reads legal
  obtain ⟨first, _, cut, _, reached, atCut, _, _, _, _, retains, _⟩ :=
    characteristic_fifo_cut_of_queue_replay peers atHole projected testRun ownRun replay
  exact ⟨first, cut, reached, atCut, retains⟩

private theorem follows_local_prefix {type : L} {trace : List Act}
    {tail : Scoped.Local.Async.Path Act}
    (follows : Scoped.Local.Async.Follows Scoped.Local.observes type
      (Scoped.Local.Async.Path.prepend trace tail)) :
    ∃ after, Run localStep (trace.map LocalAction.ofAsyncAction) type after ∧
      Scoped.Local.Async.Follows Scoped.Local.observes after tail := by
  obtain ⟨after, walked, remaining⟩ := follows.split_prefix
  exact ⟨after, local_run_of_followTrace walked, remaining⟩

private theorem outputs_for_queue_replay (hole blocked : Fin n) {actions : List Act}
    (allowed : ∀ action ∈ actions, action.direction = .send ∧ hole ≠ action.peer ∧ action.peer ≠ blocked)
    (before : Cfsm.Queues n (Label × List SortName)) :
    ∃ trace after, Run Cfsm.QueueStep trace before after ∧ Async.endpointTrace hole trace = actions ∧
      ∀ (event : Fifo), event ∈ trace → event.direction = .send ∧
        event.channel.sender = hole ∧ event.channel.receiver ≠ blocked := by
  induction actions generalizing before with
  | nil => exact ⟨[], before, .empty, rfl, fun _ member => (List.not_mem_nil member).elim⟩
  | cons action rest ih =>
    obtain ⟨outputs, distinct, outside⟩ := allowed action List.mem_cons_self
    let event : Fifo := ⟨.send, ⟨hole, action.peer, distinct⟩, (action.label, action.sorts)⟩
    obtain ⟨middle, queued⟩ := Cfsm.QueueStep.exists_of_enabled event before (fun impossible => nomatch impossible)
    obtain ⟨trace, after, run, seen, tracked⟩ :=
      ih (fun a member => allowed a (List.mem_cons_of_mem _ member)) middle
    refine ⟨event :: trace, after, .cons queued run, ?_, ?_⟩
    · have exactAction : Async.endpointAction event = action := by
        cases action
        cases outputs
        rfl
      change Async.endpointTrace hole ([event] ++ trace) = _
      rw [Async.endpointTrace_append, seen]
      simp [Async.endpointTrace, Cfsm.Event.subject, event, exactAction]
    · intro sent member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨rfl, rfl, outside⟩
      · exact tracked sent later

private theorem queues_unchanged_outside {trace : List Fifo} {before after : Cfsm.Queues n (Label × List SortName)}
    (run : Run Cfsm.QueueStep trace before after) (channel : Cfsm.Channel n)
    (unused : ∀ event ∈ trace, channel ≠ Cfsm.Event.channel event) :
    after channel = before channel := by
  induction run with
  | empty => rfl
  | cons first _ ih =>
    exact (ih (fun event member => unused event (List.mem_cons_of_mem _ member))).trans
      (first.2 channel (unused _ List.mem_cons_self))

/-- Replay up to the first pending tester output. Already performed
outputs from later rounds are present in the queues, and none can be
on the channel of the pending output. -/
theorem characteristic_fifo_before_pending_output {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends}
    {tested performed : List LocalAct} {pending later : List Act} {barrier : Act}
    (peers : peersDistinct hole tester) (candidatePeers : peersDistinct hole candidate)
    (atHole : endpoints hole = candidate) (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) (pending ++ barrier :: later))
    (inputs : ∀ action ∈ pending, action.direction = .receive) (sends : barrier.direction = .send) :
    ∃ trace after boundary next,
      Run Async.Configuration.step trace (.initial endpoints) after ∧
      after.endpoints hole = candidateNext ∧ CharacteristicPeers hole boundary after.endpoints ∧
      Scoped.Local.Step .send barrier.peer barrier.label barrier.sorts boundary next ∧
      hole ≠ barrier.peer ∧
      ∀ channel : Cfsm.Channel n, (channel.sender ≠ hole ∨ channel.receiver = barrier.peer) →
        after.queues channel =
          if channel.receiver = hole then Async.endpointMessages .receive channel.sender pending else [] := by
  obtain ⟨front, suffix, extra, testedEq, replay, selected, permitted⟩ := matched.before_unmatched_output sends
  have original : tested = front.map LocalAction.ofAsyncAction ++
      LocalAction.ofAsyncAction barrier :: suffix.map LocalAction.ofAsyncAction := by
    have expanded := congrArg (List.map LocalAction.ofAsyncAction) testedEq
    rw [List.map_map] at expanded
    have inverse : LocalAction.ofAsyncAction ∘ LocalAction.toAsyncAction = (id : LocalAct → LocalAct) := by
      funext action
      cases action
      rfl
    simpa only [inverse, List.map_id, List.map_append, List.map_cons] using expanded
  have prefixRun : Run localStep (front.map LocalAction.ofAsyncAction ++
      LocalAction.ofAsyncAction barrier :: suffix.map LocalAction.ofAsyncAction) tester testerNext :=
    original ▸ testRun
  obtain ⟨boundary, earlier, atBarrier⟩ := prefixRun.split_append (front.map LocalAction.ofAsyncAction)
  cases atBarrier with
  | @cons _ _ next _ _ output _ =>
    have prefixView := endpointTrace_rounds_hole hole (front.map LocalAction.ofAsyncAction)
      (distinct_in_local_trace earlier peers)
    rw [LocalAction.map_ofAsyncAction_toAsyncAction] at prefixView
    obtain ⟨reference, residual, samePeers, laterPeers, ordered⟩ :=
      characteristic_fifo_reference peers projected earlier
    have canSend (act : Act) (member : act ∈ extra) :
        act.direction = .send ∧ hole ≠ act.peer ∧ act.peer ≠ barrier.peer := by
      obtain ⟨sends, outside⟩ := permitted act member
      obtain ⟨action, present, equal⟩ := List.mem_map.mp (selected.subset member)
      refine ⟨sends, ?_, outside⟩
      rw [← equal]
      exact distinct_in_local_trace ownRun candidatePeers action present
    obtain ⟨queuedOutputs, final, enqueues, outputView, outputChannels⟩ :=
      outputs_for_queue_replay hole barrier.peer canSend Cfsm.emptyQueues
    have feasible := (Async.Configuration.queue_run ordered).append enqueues
    have originalView : Async.endpointTrace hole
        (fifoRounds hole (front.map LocalAction.ofAsyncAction) ++ queuedOutputs) = front ++ extra := by
      rw [Async.endpointTrace_append, prefixView, outputView]
    obtain ⟨first, remaining, cut, begins, finishes, performedView, pendingView, otherViews⟩ :=
      Async.exists_fifo_queue_cut_of_matches hole feasible originalView replay
    obtain ⟨reached, buffers, queueRun, noHole, peerView, queueShape⟩ :=
      Async.defer_endpoint_receives hole finishes (pendingView.symm ▸ inputs)
    let ends (role : Fin n) := if role = hole then candidateNext else residual role
    let state : Types := ⟨ends, buffers⟩
    have moves : Run Async.Configuration.step (first ++ reached) (.initial endpoints) state := by
      apply Async.Configuration.run_of_endpoint_runs (before := .initial endpoints) (after := state)
        (begins.append queueRun)
      intro role
      by_cases active : role = hole
      · subst role
        rw [Async.endpointTrace_append, noHole, performedView, List.append_nil]
        simpa [Async.Configuration.initial, state, ends, atHole] using map_local_run ownRun
      · have ghost : Async.endpointTrace role queuedOutputs = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro act present
          obtain ⟨event, member, shown⟩ := List.mem_filterMap.mp present
          obtain ⟨direction, sender, _⟩ := outputChannels event member
          simp [Cfsm.Event.subject, direction, sender, Ne.symm active] at shown
        have view : Async.endpointTrace role (first ++ reached) =
            Async.endpointTrace role (fifoRounds hole (front.map LocalAction.ofAsyncAction)) := by
          rw [Async.endpointTrace_append, peerView role active, ← Async.endpointTrace_append,
            otherViews role active, Async.endpointTrace_append, ghost, List.append_nil]
        rw [view]
        simpa [Async.Configuration.initial, state, ends, active, samePeers role active] using
          Async.Configuration.endpoint_run ordered role
    have distinct : hole ≠ barrier.peer :=
      distinct_in_local_trace prefixRun peers _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨first ++ reached, state, boundary, next, moves, by simp [state, ends], ?_, ?_, distinct, ?_⟩
    · intro role outside
      simpa [state, ends, outside] using laterPeers role outside
    · simpa only [localStep, LocalAction.ofAsyncAction, sends] using output
    · intro channel outside
      have empty : final channel = [] := by
        apply queues_unchanged_outside enqueues channel
        intro event present same
        obtain ⟨_, sentBy, sentTo⟩ := outputChannels event present
        subst channel
        exact outside.elim (fun outside => outside sentBy) (fun outside => sentTo outside)
      change buffers channel = _
      rw [queueShape, pendingView, empty, List.append_nil]

/-- A SISO refutation can be replayed up to its terminal failure in the
characteristic environment. At that cut the unmatched tester actions
are recorded alongside their feasible queue trace and peer continuations. -/
theorem characteristic_fifo_refutation_cut {hole : Fin n} {tester candidate : L} {endpoints : Ends}
    {left right : Scoped.Local.Async.Path Act}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (followsLeft : Scoped.Local.Async.Follows Scoped.Local.observes candidate left)
    (followsRight : Scoped.Local.Async.Follows Scoped.Local.observes tester right)
    (refutes : Scoped.Local.Async.Refutes left right) :
    ∃ (first remaining : List Fifo) (cut : Types) (finalPeers : Ends)
      (testerTail : L) (leftTail rightTail : Scoped.Local.Async.Path Act),
      Run Async.Configuration.step first (.initial endpoints) cut ∧
      Scoped.Local.Async.Follows Scoped.Local.observes (cut.endpoints hole) leftTail ∧
      Scoped.Local.Async.Follows Scoped.Local.observes testerTail rightTail ∧
      Scoped.Local.Async.TerminalFailure leftTail
        (Scoped.Local.Async.Path.prepend (Async.endpointTrace hole remaining) rightTail) ∧
      Run Cfsm.QueueStep remaining cut.queues Cfsm.emptyQueues ∧
      CharacteristicPeers hole testerTail finalPeers ∧
      ∀ role, role ≠ hole → Run
        (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
        (Async.endpointTrace role remaining) (cut.endpoints role) (finalPeers role) := by
  obtain ⟨performed, tested, pending, leftTail, rightTail, leftEq, rightEq, matched, terminal⟩ :=
    refutes.exists_terminal_prefix
  obtain ⟨candidateTail, ownRun, followsLeftTail⟩ := follows_local_prefix (leftEq ▸ followsLeft)
  obtain ⟨testerTail, testRun, followsRightTail⟩ := follows_local_prefix (rightEq ▸ followsRight)
  have matchRuns : Scoped.Local.Async.Refinement.MatchesPrefix
      ((performed.map LocalAction.ofAsyncAction).map LocalAction.toAsyncAction)
      ((tested.map LocalAction.ofAsyncAction).map LocalAction.toAsyncAction) pending := by
    simpa only [LocalAction.map_ofAsyncAction_toAsyncAction] using matched
  obtain ⟨first, remaining, cut, finalPeers, reached, atCut, queueRun, pendingOrder, expectedPeers, peerRuns⟩ :=
    characteristic_fifo_matched_cut peers atHole projected testRun ownRun matchRuns
  exact ⟨first, remaining, cut, finalPeers, testerTail, leftTail, rightTail, reached,
    atCut.symm ▸ followsLeftTail, followsRightTail, pendingOrder.symm ▸ terminal, queueRun,
    expectedPeers, peerRuns⟩

/-- When a finite replay matches all tested actions, complete the
remaining peer actions and return to an empty-queue round boundary. -/
theorem characteristic_fifo_completed_match {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends} {tested performed : List LocalAct}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) []) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) := by
  obtain ⟨first, remaining, cut, after, early, atCandidate, buffers, noMore, afterProjected, peerRuns⟩ :=
    characteristic_fifo_matched_cut peers atHole projected testRun ownRun matched
  let next (role : Fin n) := if role = hole then candidateNext else after role
  have finish : Run Async.Configuration.step remaining cut (.initial next) := by
    apply Async.Configuration.run_of_endpoint_runs buffers
    intro role
    by_cases active : role = hole
    · subst role
      simp only [Async.Configuration.initial, atCandidate, next, ite_true, noMore]
      exact .empty
    · simpa only [Async.Configuration.initial, next, ite_eq_right active] using peerRuns role active
  exact ⟨next, first ++ remaining, by simp [next], fun role outside => by
    simpa only [next, ite_eq_right outside] using afterProjected role outside, early.append finish⟩

/-- A finite block of tester rounds can be replayed in the replacement's
SISO action order. Every peer reaches its original round continuation and
all queues are empty again at the end of the block. -/
theorem characteristic_fifo_finite_refines {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends} {tested performed : List LocalAct}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (related : Scoped.Local.Async.Refines
      (Scoped.Local.Async.Path.prepend (performed.map LocalAction.toAsyncAction) .end)
      (Scoped.Local.Async.Path.prepend (tested.map LocalAction.toAsyncAction) .end)) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) :=
  characteristic_fifo_completed_match peers atHole projected testRun ownRun related.matches_finite

/-- One legal SISO anticipation can be replayed across a finite block of
characteristic rounds, reaching the same boundary at every peer. -/
theorem characteristic_fifo_anticipation {hole peer : Fin n} {direction : Direction}
    {tester testerNext candidate candidateNext : L}
    {label : Label} {sorts : List SortName} {skipped : List LocalAct} {endpoints : Ends}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (canCross : ∀ action ∈ skipped, (LocalAction.toAsyncAction (direction, peer, label, sorts)).CanOvertake
      action.toAsyncAction)
    (testRun : Run localStep (skipped ++ [(direction, peer, label, sorts)]) tester testerNext)
    (ownRun : Run localStep ((direction, peer, label, sorts) :: skipped) candidate candidateNext) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) := by
  apply characteristic_fifo_finite_refines peers atHole projected testRun ownRun
  simp only [List.map_append, List.map_cons, List.map_nil, Scoped.Local.Async.Path.prepend_append]
  apply Scoped.Local.Async.Refines.of_step
  refine .matchAction _ _ _ _ ?_ (fun _ _ _ => Iff.rfl) (Scoped.Local.Async.Refines.refl _)
  intro action member
  obtain ⟨crossed, present, rfl⟩ := List.mem_map.mp member
  exact canCross crossed present

/-- The replacement can enqueue its anticipated output ahead of the
overtaken rounds, with the same residual tester peers. -/
theorem characteristic_fifo_anticipated_send {hole peer : Fin n}
    {tester testerNext candidate candidateNext : L}
    {label : Label} {sorts : List SortName} {skipped : List LocalAct} {endpoints : Ends}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (canCross : ∀ action ∈ skipped, action.1 = .receive ∨ peer ≠ action.2.1)
    (testRun : Run localStep (skipped ++ [(.send, peer, label, sorts)]) tester testerNext)
    (ownRun : Run localStep ((.send, peer, label, sorts) :: skipped) candidate candidateNext) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) :=
  characteristic_fifo_anticipation peers atHole projected canCross testRun ownRun

/-- The replacement can receive a later input before the earlier inputs
from other peers, with the same residual tester peers. -/
theorem characteristic_fifo_anticipated_receive {hole peer : Fin n}
    {tester testerNext candidate candidateNext : L}
    {label : Label} {sorts : List SortName} {skipped : List LocalAct} {endpoints : Ends}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (canCross : ∀ action ∈ skipped, action.1 = .receive ∧ peer ≠ action.2.1)
    (testRun : Run localStep (skipped ++ [(.receive, peer, label, sorts)]) tester testerNext)
    (ownRun : Run localStep ((.receive, peer, label, sorts) :: skipped) candidate candidateNext) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) :=
  characteristic_fifo_anticipation peers atHole projected canCross testRun ownRun

end Mpst.Scoped.Global
