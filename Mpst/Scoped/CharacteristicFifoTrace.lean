import Mpst.Scoped.AsyncFairRendezvous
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

private def toAction (action : LocalAct) : Act :=
  ⟨action.1, action.2.1, action.2.2.1, action.2.2.2⟩

private theorem endpointTrace_pair (role : Fin n) (message : Comm) :
    Async.endpointTrace role (Async.rendezvousTrace [message]) = (traceAt role [message]).map toAction := by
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
      (traceAt role communications).map toAction := by
  have split (first rest : List Fifo) :
      Async.endpointTrace role (first ++ rest) = Async.endpointTrace role first ++ Async.endpointTrace role rest :=
    List.filterMap_append
  have localSplit (first rest : List Comm) : traceAt role (first ++ rest) = traceAt role first ++ traceAt role rest :=
    List.filterMap_append
  induction communications with
  | nil => rfl
  | cons first rest ih =>
    change Async.endpointTrace role (Async.rendezvousTrace [first] ++ Async.rendezvousTrace rest) =
      (traceAt role ([first] ++ rest)).map toAction
    rw [split, localSplit, List.map_append, endpointTrace_pair, ih]

private theorem map_local_run {trace : List LocalAct} {before after : L}
    (run : Run localStep trace before after) :
    Run (fun (action : Act) => Scoped.Local.Step action.direction action.peer action.label action.sorts)
      (trace.map toAction) before after := by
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

private theorem endpointTrace_rounds_hole (hole : Fin n) (trace : List LocalAct)
    (distinct : ∀ action ∈ trace, hole ≠ action.2.1) :
    Async.endpointTrace hole (fifoRounds hole trace) = trace.map toAction := by
  induction trace with
  | nil => rfl
  | cons action rest ih =>
    have different := distinct action List.mem_cons_self
    have follows : Async.endpointTrace hole (fifoRound hole action) = [toAction action] := by
      rw [fifoRound, dite_eq_left different, endpointTrace_rendezvous, traceAt_round_hole]
      cases action
      rfl
    have appendTrace (first last : List Fifo) :
        Async.endpointTrace hole (first ++ last) =
          Async.endpointTrace hole first ++ Async.endpointTrace hole last := List.filterMap_append
    change Async.endpointTrace hole (fifoRound hole action ++ fifoRounds hole rest) = _
    rw [appendTrace, follows, ih (fun other mem => distinct other (List.mem_cons_of_mem _ mem))]
    rfl

private theorem round_avoids_overtaking_send {hole receiver : Fin n} (different : hole ≠ receiver)
    {action : LocalAct} (canCross : action.1 = .receive ∨ receiver ≠ action.2.1)
    {event : Fifo} (present : event ∈ fifoRound hole action) :
    event.channel ≠ ⟨hole, receiver, different⟩ := by
  by_cases distinct : hole ≠ action.2.1
  · simp only [fifoRound, dite_eq_left distinct, Async.rendezvousTrace, List.mem_flatMap] at present
    obtain ⟨message, inRound, performs⟩ := present
    have channel : event.channel = ⟨message.sender, message.receiver, message.distinct⟩ := by
      rcases List.mem_cons.mp performs with rfl | last
      · rfl
      · obtain rfl := List.mem_singleton.mp last
        rfl
    intro same
    have sender : message.sender = hole := congrArg Cfsm.Channel.sender (channel.symm.trans same)
    have target : message.receiver = receiver := congrArg Cfsm.Channel.receiver (channel.symm.trans same)
    rcases List.mem_cons.mp inRound with rfl | relay
    · rcases action with ⟨direction, peer, label, sorts⟩
      cases direction with
      | receive => exact distinct sender.symm
      | send => exact (canCross.resolve_left (by intro h; cases h)) target.symm
    · obtain ⟨channel, onRing, rfl⟩ := List.mem_map.mp relay
      exact (relayRing_avoids distinct.symm onRing).1 sender
  · simp [fifoRound, distinct] at present

/-- A tester can see its original rounds when the replacement moves a send
ahead of legally overtaken actions. The send is enqueued early, and the
receiver takes it at its original round without changing any relay order. -/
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
      Run Async.Configuration.step fifo (.initial endpoints) (.initial next) := by
  let sending : LocalAct := (.send, peer, label, sorts)
  have distinct := distinct_in_local_trace testRun peers
  have different : hole ≠ peer := distinct sending (List.mem_append_right _ List.mem_cons_self)
  let message := characteristicAction hole .send peer different label sorts
  let event : Fifo := Async.Event.toCfsm ⟨.send, message⟩
  let remaining := Async.Event.toCfsm ⟨.receive, message⟩ ::
    Async.rendezvousTrace ((relayRing hole peer).map (relayMessage label))
  have opening : fifoRound hole sending = event :: remaining := by
    rw [fifoRound, dite_eq_left different]
    rfl
  let before (role : Fin n) := if role = hole then tester else endpoints role
  have alsoProjected : CharacteristicPeers hole tester before := by
    intro role outside
    simpa only [before, ite_eq_right outside] using projected role outside
  obtain ⟨after, _, afterProjected, ordered⟩ :=
    characteristic_fifo_prefix_exact peers (show before hole = tester by simp [before]) alsoProjected testRun testRun
  have orderedTrace : fifoRounds hole (skipped ++ [sending]) = fifoRounds hole skipped ++ event :: remaining := by
    simp only [fifoRounds, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, opening]
  rw [orderedTrace] at ordered
  let next (role : Fin n) := if role = hole then candidateNext else after role
  refine ⟨next, event :: fifoRounds hole skipped ++ remaining, by simp [next], ?_, ?_⟩
  · intro role outside
    simpa only [next, ite_eq_right outside] using afterProjected role outside
  · refine Async.Configuration.move_earlier_with_endpoint_run
      (replacement := .initial endpoints) (residual := .initial next) ordered ?_ rfl rfl ?_ ?_
    · intro other member
      obtain ⟨action, skippedAction, eventInRound⟩ := List.mem_flatMap.mp member
      exact round_avoids_overtaking_send different (canCross action skippedAction) eventInRound
    · intro role inactive
      have outside : role ≠ hole := inactive
      exact ⟨by simp [before, outside, Async.Configuration.initial],
        by simp [next, outside, Async.Configuration.initial]⟩
    · change Run _ (Async.endpointTrace hole (event :: fifoRounds hole skipped ++ remaining))
        (endpoints hole) (next hole)
      rw [atHole, show next hole = candidateNext by simp [next]]
      have eventSubject : event.subject = hole := rfl
      have selected : Async.endpointAction event = toAction sending := rfl
      have silent : Async.endpointTrace hole remaining = [] := by
        have onlySend := endpointTrace_rounds_hole hole [sending]
          (fun action present => distinct action (List.mem_append_right _ present))
        simp only [fifoRounds, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil] at onlySend
        rw [opening] at onlySend
        simpa only [Async.endpointTrace, List.filterMap_cons, eventSubject, ite_true, selected,
          List.cons.injEq, true_and] using onlySend
      have skippedTrace := endpointTrace_rounds_hole hole skipped
        (fun action member => distinct action (List.mem_append_left _ member))
      have traceEq : Async.endpointTrace hole (event :: fifoRounds hole skipped ++ remaining) =
          (sending :: skipped).map toAction := by
        change Async.endpointTrace hole ((event :: fifoRounds hole skipped) ++ remaining) = _
        rw [Async.endpointTrace_append, silent, List.append_nil]
        simp only [Async.endpointTrace, List.filterMap_cons, eventSubject, ite_true, selected]
        exact congrArg (_ :: ·) skippedTrace
      rw [traceEq]
      exact map_local_run ownRun

end Mpst.Scoped.Global
