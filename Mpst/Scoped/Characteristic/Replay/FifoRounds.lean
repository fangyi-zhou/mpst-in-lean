import Mpst.Scoped.Async.Execution.FairRendezvous
import Mpst.Scoped.Async.Execution.FiniteReplay
import Mpst.Scoped.Characteristic.Rounds
import Mpst.Theory.Fifo.LivenessTransfer

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName
local notation "Comm" => Communication (Fin n) Label SortName
local notation "Act" => Scoped.Local.Async.Action (Fin n) Label SortName
local notation "LocalAct" => LocalAction (Fin n) Label SortName

/-- Read a characteristic local action as an action of SISO refinement. -/
def LocalAction.toAsyncAction (action : LocalAct) : Act :=
  ⟨action.1, action.2.1, action.2.2.1, action.2.2.2⟩

private theorem receives_from_traceAt {hole role : Fin n} (outside : role ≠ hole)
    (trace : List Comm) :
    Async.endpointMessages .receive hole ((traceAt role trace).map LocalAction.toAsyncAction) =
      trace.filterMap (fun message =>
        if message.sender = hole ∧ message.receiver = role then some (message.label, message.payloads) else none) := by
  induction trace with
  | nil => rfl
  | cons message rest ih =>
    by_cases sends : role = message.sender
    · have foreign : message.sender ≠ hole := sends ▸ outside
      simpa [traceAt, atRole, sends, foreign, LocalAction.toAsyncAction, Async.endpointMessages] using ih
    · by_cases receives : role = message.receiver
      · subst role
        by_cases fromHole : message.sender = hole <;>
          simpa [traceAt, atRole, sends, outside, fromHole, LocalAction.toAsyncAction,
            Async.endpointMessages, Function.comp_def] using ih
      · simpa [traceAt, atRole, sends, receives, Ne.symm receives] using ih

private theorem receives_from_linearRounds {hole role : Fin n}
    (outside : role ≠ hole) {tested : List LocalAct} (distinct : ∀ action ∈ tested, hole ≠ action.2.1) :
    Async.endpointMessages .receive hole ((traceAt role (linearRounds hole tested)).map LocalAction.toAsyncAction) =
      Async.endpointMessages .send role (tested.map LocalAction.toAsyncAction) := by
  rw [receives_from_traceAt outside]
  let pick (message : Comm) :=
    if message.sender = hole ∧ message.receiver = role then some (message.label, message.payloads) else none
  change (linearRounds hole tested).filterMap pick = _
  induction tested with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := first
    have different : hole ≠ peer := distinct _ List.mem_cons_self
    have later := ih (fun action member => distinct action (List.mem_cons_of_mem _ member))
    have noRelay : ((relayRing hole peer).map (relayMessage label)).filterMap pick = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro payload seen
      obtain ⟨message, comesFromRing, kept⟩ := List.mem_filterMap.mp seen
      obtain ⟨channel, onRing, rfl⟩ := List.mem_map.mp comesFromRing
      simp [pick, relayMessage, (relayRing_avoids different.symm onRing).1] at kept
    have rounds : linearRounds hole ((direction, peer, label, sorts) :: rest) =
        roundTrace hole direction peer different label sorts ++ linearRounds hole rest := by
      simp [linearRounds, different]
    rw [rounds, List.filterMap_append, later]
    unfold roundTrace
    rw [List.filterMap_cons, noRelay]
    cases direction
    · by_cases active : peer = role <;>
        simp [pick, characteristicAction, characteristicChannel, LocalAction.toAsyncAction, Async.endpointMessages, active]
    · simp [pick, characteristicAction, characteristicChannel, LocalAction.toAsyncAction, Async.endpointMessages, different.symm]

/-- The signatures a characteristic peer can read from the hole are
a FIFO prefix of the linear tester's sends to that peer. Relay messages
cannot add a receive from the hole. -/
theorem characteristicPeer_receive_prefix_of_linear {hole role : Fin n} (outside : role ≠ hole)
    {tested performed : List LocalAct} {endpoint after : L}
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (projected : characteristicPeer hole role (linearEndpoint tested) = some endpoint)
    (run : Run localStep performed endpoint after) :
    Async.endpointMessages .receive hole (performed.map LocalAction.toAsyncAction) <+:
      Async.endpointMessages .send role (tested.map LocalAction.toAsyncAction) := by
  rw [characteristicPeer_linear distinct projected] at run
  have prefixTrace := (linearEndpoint_prefix run).map LocalAction.toAsyncAction
  rw [← receives_from_linearRounds outside distinct]
  exact prefixTrace.filterMap _

private theorem endpointTrace_pair (role : Fin n) (message : Comm) :
    Async.endpointTrace role (Async.rendezvousTrace [message]) = (traceAt role [message]).map LocalAction.toAsyncAction := by
  let send : Fifo := Async.Event.toCfsm ⟨.send, message⟩
  let receive : Fifo := Async.Event.toCfsm ⟨.receive, message⟩
  change Async.endpointTrace role [send, receive] = _
  by_cases sender : role = message.sender
  · subst role
    have sends : send.subject = message.sender := rfl
    have receives : receive.subject ≠ message.sender := message.distinct.symm
    simp only [Async.endpointTrace, List.filterMap_cons, sends, ite_true, receives, ite_false,
      List.filterMap_nil, traceAt, atRole, List.map_cons, List.map_nil]
    rfl
  · by_cases receiver : role = message.receiver
    · subst role
      have sends : send.subject ≠ message.receiver := message.distinct
      have receives : receive.subject = message.receiver := rfl
      simp only [Async.endpointTrace, List.filterMap_cons, sends, ite_false, receives, ite_true,
        List.filterMap_nil, traceAt, atRole, sender, List.map_cons, List.map_nil]
      rfl
    · have sends : send.subject ≠ role := Ne.symm sender
      have receives : receive.subject ≠ role := Ne.symm receiver
      simp only [Async.endpointTrace, List.filterMap_cons, sends, ite_false, receives,
        List.filterMap_nil, traceAt, atRole, sender, receiver, List.map_nil]

/-- Projecting both sides of each rendezvous gives the corresponding local trace. -/
theorem endpointTrace_rendezvous (role : Fin n) (communications : List Comm) :
    Async.endpointTrace role (Async.rendezvousTrace communications) =
      (traceAt role communications).map LocalAction.toAsyncAction := by
  have split (first rest : List Fifo) :
      Async.endpointTrace role (first ++ rest) = Async.endpointTrace role first ++ Async.endpointTrace role rest :=
    List.filterMap_append
  have localSplit (first rest : List Comm) : traceAt role (first ++ rest) = traceAt role first ++ traceAt role rest :=
    List.filterMap_append
  induction communications with
  | nil => rfl
  | cons first rest ih =>
    change Async.endpointTrace role (Async.rendezvousTrace [first] ++ Async.rendezvousTrace rest) =
      (traceAt role ([first] ++ rest)).map LocalAction.toAsyncAction
    rw [split, localSplit, List.map_append, endpointTrace_pair, ih]

theorem map_local_run {trace : List LocalAct} {before after : L}
    (run : Run localStep trace before after) :
    Run (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
      (trace.map LocalAction.toAsyncAction) before after := by
  induction run with
  | empty => exact .empty
  | cons move _ ih => exact .cons move ih

private theorem rendezvous_queues (communications : List Comm) :
    Run Cfsm.QueueStep (Async.rendezvousTrace communications) Cfsm.emptyQueues Cfsm.emptyQueues := by
  induction communications with
  | nil => exact .empty
  | cons message rest ih =>
    let send : Fifo := Async.Event.toCfsm ⟨.send, message⟩
    let receive : Fifo := Async.Event.toCfsm ⟨.receive, message⟩
    let queued : Cfsm.Queues n (Label × List SortName) :=
      fun channel => if channel = send.channel then [send.message] else []
    have enqueue : Cfsm.QueueStep send Cfsm.emptyQueues queued := by
      refine ⟨?_, fun channel other => ?_⟩
      · change queued send.channel = Cfsm.emptyQueues send.channel ++ [send.message]
        simp [queued, Cfsm.emptyQueues]
      · simp [queued, Cfsm.emptyQueues, other]
    have dequeue : Cfsm.QueueStep receive queued Cfsm.emptyQueues := by
      refine ⟨?_, fun channel other => ?_⟩
      · change queued send.channel = send.message :: Cfsm.emptyQueues send.channel
        simp [queued, Cfsm.emptyQueues]
      · change Cfsm.emptyQueues channel = queued channel
        simp [queued, Cfsm.emptyQueues, show channel ≠ send.channel from other]
    exact .cons enqueue (.cons dequeue ih)

/-- At a round boundary, every endpoint outside the hole is the
characteristic projection of the current tester continuation. -/
def CharacteristicPeers (hole : Fin n) (tester : L) (endpoints : Ends) : Prop :=
  ∀ role, role ≠ hole → characteristicEndpoint hole role tester = some (endpoints role)

/-- A candidate and tester that can perform the same action can complete a
characteristic FIFO round. All relay messages are consumed, the tester's
peers return to projections of its continuation, and the hole holds the
candidate's continuation. -/
theorem characteristic_fifo_round {hole peer : Fin n} {tester testerNext candidate candidateNext : L}
    {direction : Direction} {label : Label} {sorts : List SortName} {endpoints : Ends}
    (different : hole ≠ peer) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testStep : Scoped.Local.Step direction peer label sorts tester testerNext)
    (ownStep : Scoped.Local.Step direction peer label sorts candidate candidateNext) :
    ∃ next : Ends,
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
      Run Async.Configuration.step
        (Async.rendezvousTrace (roundTrace hole direction peer different label sorts))
        (.initial endpoints) (.initial next) := by
  classical
  let trace := roundTrace hole direction peer different label sorts
  have continues (role : Fin n) :
      ∃ endpoint, (role = hole → endpoint = candidateNext) ∧
        (role ≠ hole → characteristicEndpoint hole role testerNext = some endpoint) ∧
        Run localStep (traceAt role trace) (endpoints role) endpoint := by
    by_cases here : role = hole
    · subst role
      refine ⟨candidateNext, fun _ => rfl, fun outside => (outside rfl).elim, ?_⟩
      rw [atHole, traceAt_round_hole]
      exact .cons ownStep .empty
    · have selected := projected role here
      simp only [characteristicEndpoint, ite_eq_right here] at selected
      obtain ⟨next, nextProjected, moves⟩ :=
        characteristicPeer_round (distinct := different) testStep selected
      refine ⟨next, fun same => (here same).elim, fun _ => ?_, moves⟩
      simpa only [characteristicEndpoint, ite_eq_right here] using nextProjected
  let next (role : Fin n) := (continues role).choose
  refine ⟨next, (continues hole).choose_spec.1 rfl,
    fun role away => (continues role).choose_spec.2.1 away, ?_⟩
  apply Async.Configuration.run_of_endpoint_runs (rendezvous_queues trace)
  intro role
  rw [endpointTrace_rendezvous]
  exact map_local_run (continues role).choose_spec.2.2

private def fifoRound (hole : Fin n) (action : LocalAct) : List Fifo :=
  if different : hole ≠ action.2.1 then
    Async.rendezvousTrace (roundTrace hole action.1 action.2.1 different action.2.2.1 action.2.2.2)
  else []

def fifoRounds (hole : Fin n) (trace : List LocalAct) : List Fifo :=
  trace.flatMap (fifoRound hole)

private theorem characteristic_fifo_prefix_exact {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {trace : List LocalAct} {endpoints : Ends}
    (peers : peersDistinct hole tester)
    (atHole : endpoints hole = candidate) (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep trace tester testerNext)
    (ownRun : Run localStep trace candidate candidateNext) :
    ∃ (next : Ends),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
        Run Async.Configuration.step (fifoRounds hole trace) (.initial endpoints) (.initial next) := by
  induction testRun generalizing endpoints candidate candidateNext with
  | empty =>
    cases ownRun
    exact ⟨endpoints, atHole, projected, .empty⟩
  | @cons action before middle after rest testStep _ ih =>
    cases ownRun with
    | cons ownStep remaining =>
      obtain ⟨different, stillDistinct⟩ := peersDistinct_step peers testStep
      obtain ⟨next, continues, peersNext, round⟩ :=
        characteristic_fifo_round different atHole projected testStep ownStep
      obtain ⟨last, atLast, peersLast, rests⟩ := ih stillDistinct continues peersNext remaining
      refine ⟨last, atLast, peersLast, ?_⟩
      simpa only [fifoRounds, List.flatMap_cons, fifoRound, dite_eq_left different] using round.append rests

/-- An arbitrary finite local trace shared by the tester and replacement
can be replayed as complete characteristic rounds from empty queues. -/
theorem characteristic_fifo_prefix {hole : Fin n} {tester testerNext candidate candidateNext : L}
    {trace : List LocalAct} {endpoints : Ends}
    (peers : peersDistinct hole tester)
    (atHole : endpoints hole = candidate) (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep trace tester testerNext)
    (ownRun : Run localStep trace candidate candidateNext) :
    ∃ (next : Ends) (fifo : List Fifo),
      next hole = candidateNext ∧ CharacteristicPeers hole testerNext next ∧
        Run Async.Configuration.step fifo (.initial endpoints) (.initial next) := by
  obtain ⟨next, atNext, peersNext, run⟩ := characteristic_fifo_prefix_exact peers atHole projected testRun ownRun
  exact ⟨next, _, atNext, peersNext, run⟩

theorem distinct_in_local_trace {hole : Fin n} {trace : List LocalAct} {before after : L}
    (run : Run localStep trace before after) (peers : peersDistinct hole before) :
    ∀ action ∈ trace, hole ≠ action.2.1 := by
  induction run with
  | empty => exact fun _ missing => (List.not_mem_nil missing).elim
  | cons moved _ ih =>
    obtain ⟨different, stillDistinct⟩ := peersDistinct_step peers moved
    intro action member
    rcases List.mem_cons.mp member with rfl | later
    · exact different
    · exact ih stillDistinct action later

private theorem endpointTrace_round_hole (hole : Fin n) (action : LocalAct)
    (different : hole ≠ action.2.1) :
    Async.endpointTrace hole (fifoRound hole action) = [LocalAction.toAsyncAction action] := by
  rw [fifoRound, dite_eq_left different, endpointTrace_rendezvous, traceAt_round_hole]
  cases action
  rfl

theorem endpointTrace_rounds_hole (hole : Fin n) (trace : List LocalAct)
    (distinct : ∀ action ∈ trace, hole ≠ action.2.1) :
    Async.endpointTrace hole (fifoRounds hole trace) = trace.map LocalAction.toAsyncAction := by
  induction trace with
  | nil => rfl
  | cons action rest ih =>
    have different := distinct action List.mem_cons_self
    have appendTrace (first last : List Fifo) :
        Async.endpointTrace hole (first ++ last) =
          Async.endpointTrace hole first ++ Async.endpointTrace hole last := List.filterMap_append
    change Async.endpointTrace hole (fifoRound hole action ++ fifoRounds hole rest) = _
    rw [appendTrace, endpointTrace_round_hole hole action different, ih (fun other mem => distinct other (List.mem_cons_of_mem _ mem))]
    rfl

theorem characteristic_fifo_reference {hole : Fin n} {tester testerNext : L}
    {trace : List LocalAct} {endpoints : Ends}
    (distinct : peersDistinct hole tester) (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep trace tester testerNext) :
    ∃ (before after : Ends), (∀ role, role ≠ hole → before role = endpoints role) ∧
      CharacteristicPeers hole testerNext after ∧
      Run Async.Configuration.step (fifoRounds hole trace) (.initial before) (.initial after) := by
  let before (role : Fin n) := if role = hole then tester else endpoints role
  have same (role : Fin n) (outside : role ≠ hole) : before role = endpoints role := by simp [before, outside]
  have views : CharacteristicPeers hole tester before :=
    fun role outside => (same role outside).symm ▸ projected role outside
  obtain ⟨after, _, projectedAfter, run⟩ :=
    characteristic_fifo_prefix_exact distinct (show before hole = tester by simp [before]) views testRun testRun
  exact ⟨before, after, same, projectedAfter, run⟩

theorem characteristic_fifo_cut_of_queue_replay {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends}
    {tested performed : List LocalAct} {pending : List Act}
    {retains : Cfsm.Queues n (Label × List SortName) → Prop}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (replay : ∀ trace : List Fifo, Run Cfsm.QueueStep trace Cfsm.emptyQueues Cfsm.emptyQueues →
      Async.endpointTrace hole trace = tested.map LocalAction.toAsyncAction →
      ∃ first remaining buffers, Run Cfsm.QueueStep first Cfsm.emptyQueues buffers ∧
        Run Cfsm.QueueStep remaining buffers Cfsm.emptyQueues ∧
        Async.endpointTrace hole first = performed.map LocalAction.toAsyncAction ∧
        Async.endpointTrace hole remaining = pending ∧
        (∀ role, role ≠ hole →
          Async.endpointTrace role (first ++ remaining) = Async.endpointTrace role trace) ∧ retains buffers) :
    ∃ (first remaining : List Fifo) (cut : Types) (finalPeers : Ends),
      Run Async.Configuration.step first (.initial endpoints) cut ∧
      cut.endpoints hole = candidateNext ∧
      Run Cfsm.QueueStep remaining cut.queues Cfsm.emptyQueues ∧
      Async.endpointTrace hole remaining = pending ∧ CharacteristicPeers hole testerNext finalPeers ∧
      (∀ role, role ≠ hole → Run
        (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
        (Async.endpointTrace role remaining) (cut.endpoints role) (finalPeers role)) ∧
      retains cut.queues ∧ Async.endpointTrace hole first = performed.map LocalAction.toAsyncAction := by
  classical
  obtain ⟨before, after, beforePeers, afterProjected, ordered⟩ :=
    characteristic_fifo_reference peers projected testRun
  have exactTrace := endpointTrace_rounds_hole hole tested (distinct_in_local_trace testRun peers)
  obtain ⟨first, remaining, buffers, early, late, atOwnTrace, pendingOrder, atPeerTrace, preserved⟩ :=
    replay _ (Async.Configuration.queue_run ordered) exactTrace
  have walked : Run (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
      (Async.endpointTrace hole first) (endpoints hole) candidateNext := by
    simpa only [atOwnTrace, atHole] using map_local_run ownRun
  obtain ⟨cut, firstRun, atCandidate, atBuffers, peerRuns⟩ :=
    Async.Configuration.realize_replay_cut (replacement := .initial endpoints) ordered early beforePeers
      atPeerTrace walked
  exact ⟨first, remaining, cut, after, firstRun, atCandidate, atBuffers.symm ▸ late, pendingOrder,
    afterProjected, peerRuns, atBuffers.symm ▸ preserved, atOwnTrace⟩

/-- Replay only the matched part of a characteristic trace. The cut
contains the replacement continuation, the peers' actual residual
controls, and the buffers needed for the remaining tester actions.
The prefix also records the replacement's exact local actions. -/
theorem characteristic_fifo_matched_cut_with_trace {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends}
    {tested performed : List LocalAct} {pending : List Act}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) pending) :
    ∃ (first remaining : List Fifo) (cut : Types) (finalPeers : Ends),
      Run Async.Configuration.step first (.initial endpoints) cut ∧
      cut.endpoints hole = candidateNext ∧
      Run Cfsm.QueueStep remaining cut.queues Cfsm.emptyQueues ∧
      Async.endpointTrace hole remaining = pending ∧ CharacteristicPeers hole testerNext finalPeers ∧
      (∀ role, role ≠ hole → Run
        (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
        (Async.endpointTrace role remaining) (cut.endpoints role) (finalPeers role)) ∧
      Async.endpointTrace hole first = performed.map LocalAction.toAsyncAction := by
  have replay (trace : List Fifo) (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues Cfsm.emptyQueues)
      (view : Async.endpointTrace hole trace = tested.map LocalAction.toAsyncAction) :
      ∃ first remaining buffers, Run Cfsm.QueueStep first Cfsm.emptyQueues buffers ∧
        Run Cfsm.QueueStep remaining buffers Cfsm.emptyQueues ∧
        Async.endpointTrace hole first = performed.map LocalAction.toAsyncAction ∧
        Async.endpointTrace hole remaining = pending ∧
        (∀ role, role ≠ hole →
          Async.endpointTrace role (first ++ remaining) = Async.endpointTrace role trace) ∧ True := by
    obtain ⟨first, remaining, buffers, early, late, matchedOrder, pendingOrder, peerOrder⟩ :=
      Async.exists_fifo_queue_cut_of_matches hole run view matched
    exact ⟨first, remaining, buffers, early, late, matchedOrder, pendingOrder, peerOrder, trivial⟩
  obtain ⟨first, remaining, cut, finalPeers, run, atCut, queues, pendingOrder, final, peerRuns, _, performedOrder⟩ :=
    characteristic_fifo_cut_of_queue_replay peers atHole projected testRun ownRun replay
  exact ⟨first, remaining, cut, finalPeers, run, atCut, queues, pendingOrder, final, peerRuns, performedOrder⟩

/-- Replay only the matched part of a characteristic trace. The cut
contains the replacement continuation, the peers' actual residual
controls, and the buffers needed for the remaining tester actions. -/
theorem characteristic_fifo_matched_cut {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends}
    {tested performed : List LocalAct} {pending : List Act}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) pending) :
    ∃ (first remaining : List Fifo) (cut : Types) (finalPeers : Ends),
      Run Async.Configuration.step first (.initial endpoints) cut ∧
      cut.endpoints hole = candidateNext ∧
      Run Cfsm.QueueStep remaining cut.queues Cfsm.emptyQueues ∧
      Async.endpointTrace hole remaining = pending ∧ CharacteristicPeers hole testerNext finalPeers ∧
      ∀ role, role ≠ hole → Run
        (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
        (Async.endpointTrace role remaining) (cut.endpoints role) (finalPeers role) := by
  obtain ⟨first, remaining, cut, finalPeers, run, atCut, queues, pendingOrder, final, peerRuns, _⟩ :=
    characteristic_fifo_matched_cut_with_trace peers atHole projected testRun ownRun matched
  exact ⟨first, remaining, cut, finalPeers, run, atCut, queues, pendingOrder, final, peerRuns⟩

/-- Complete the peers' part of a matched prefix while leaving the
unmatched tester inputs queued at the hole. The queue contents record
exactly the unmatched signatures on each channel. -/
theorem characteristic_fifo_defer_pending_inputs {hole : Fin n}
    {tester testerNext candidate candidateNext : L} {endpoints : Ends}
    {tested performed : List LocalAct} {pending : List Act}
    (peers : peersDistinct hole tester) (atHole : endpoints hole = candidate)
    (projected : CharacteristicPeers hole tester endpoints)
    (testRun : Run localStep tested tester testerNext)
    (ownRun : Run localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map LocalAction.toAsyncAction)
      (tested.map LocalAction.toAsyncAction) pending)
    (onlyInputs : ∀ action ∈ pending, action.direction = .receive) :
    ∃ trace after, Run Async.Configuration.step trace (.initial endpoints) after ∧
      after.endpoints hole = candidateNext ∧ CharacteristicPeers hole testerNext after.endpoints ∧
      ∀ channel : Cfsm.Channel n, after.queues channel =
        if channel.receiver = hole then Async.endpointMessages .receive channel.sender pending else [] := by
  obtain ⟨first, remaining, cut, finalPeers, early, atCut, buffers, pendingOrder, atPeers, peerRuns⟩ :=
    characteristic_fifo_matched_cut peers atHole projected testRun ownRun matched
  obtain ⟨retained, queues, keeps, noHole, retainedPeers, queueShape⟩ :=
    Async.defer_endpoint_receives hole buffers (pendingOrder.symm ▸ onlyInputs)
  let controls (role : Fin n) := if role = hole then candidateNext else finalPeers role
  let after : Types := ⟨controls, queues⟩
  have holds : Run Async.Configuration.step retained cut after := by
    apply Async.Configuration.run_of_endpoint_runs keeps
    intro role
    by_cases owner : role = hole
    · subst role
      simpa [after, controls, noHole, atCut] using
        (Run.empty : Run _ [] candidateNext candidateNext)
    · simpa [after, controls, owner, retainedPeers role owner] using peerRuns role owner
  refine ⟨first ++ retained, after, early.append holds, by simp [after, controls], ?_, ?_⟩
  · intro role other
    simpa [after, controls, other] using atPeers role other
  · intro channel
    simpa [after, Cfsm.emptyQueues, pendingOrder] using queueShape channel

end Mpst.Scoped.Global
