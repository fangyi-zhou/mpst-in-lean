import Mpst.Scoped.AsyncFairRendezvous
import Mpst.Scoped.AsyncFiniteReplay
import Mpst.Scoped.CharacteristicRounds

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

private theorem endpointTrace_rendezvous (role : Fin n) (communications : List Comm) :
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

private theorem map_local_run {trace : List LocalAct} {before after : L}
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

private def fifoRounds (hole : Fin n) (trace : List LocalAct) : List Fifo :=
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

private theorem distinct_in_local_trace {hole : Fin n} {trace : List LocalAct} {before after : L}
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

private theorem endpointTrace_rounds_hole (hole : Fin n) (trace : List LocalAct)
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

private theorem characteristic_fifo_reference {hole : Fin n} {tester testerNext : L}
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
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) := by
  obtain ⟨before, after, beforePeers, afterProjected, ordered⟩ :=
    characteristic_fifo_reference peers projected testRun
  have exactTrace := endpointTrace_rounds_hole hole tested (distinct_in_local_trace testRun peers)
  obtain ⟨replay, queueReplay, atOwnTrace, atPeerTrace⟩ :=
    Async.exists_fifo_queue_replay_of_refines hole (performed.map LocalAction.toAsyncAction)
      (Async.Configuration.queue_run ordered) (exactTrace.symm ▸ related)
  let next (role : Fin n) := if role = hole then candidateNext else after role
  refine ⟨next, replay, by simp [next], fun role outside => ?_, ?_⟩
  · simpa only [next, ite_eq_right outside] using afterProjected role outside
  · refine Async.Configuration.run_of_endpoint_runs
      (before := .initial endpoints) (after := .initial next) queueReplay ?_
    intro role
    by_cases active : role = hole
    · subst role
      have atNext : next hole = candidateNext := by simp [next]
      simpa only [Async.Configuration.initial, atOwnTrace, atHole, atNext] using map_local_run ownRun
    · have atNext : next role = after role := by simp [next, active]
      simpa only [Async.Configuration.initial, atPeerTrace role active, atNext, beforePeers role active] using
        Async.Configuration.endpoint_run ordered role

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
