import Mpst

namespace Mpst.Examples.BranchAbsence

open Scoped.Local.Async

private abbrev Endpoint := Scoped.Async.Endpoint 3 String Unit
private abbrev Act := Action (Fin 3) String Unit
private abbrev Linear := Path Act

private def aLoop : Endpoint :=
  .mu (.branch (.receive, 2) "A" [] (.var 0) .nil)

private def expected : Endpoint :=
  .branch (.receive, 1) "Old" [] aLoop .nil

private def candidate : Endpoint :=
  .mu (.branch (.receive, 2) "A" [] (.var 0)
    (.cons "B" [] (.branch (.receive, 1) "Old" [] (.var 0) .nil) .nil))

private def oldAction : Act := ⟨.receive, 1, "Old", []⟩
private def aAction : Act := ⟨.receive, 2, "A", []⟩
private def bAction : Act := ⟨.receive, 2, "B", []⟩

private theorem observes_loop :
    Scoped.Local.observes aLoop (.choice .receive 2 ⟨"A", [], aLoop⟩ []) :=
  ⟨_, .unfold .branch, rfl⟩

private theorem observes_expected :
    Scoped.Local.observes expected (.choice .receive 1 ⟨"Old", [], aLoop⟩ []) :=
  ⟨_, .branch, rfl⟩

private theorem observes_candidate :
    Scoped.Local.observes candidate
      (.choice .receive 2 ⟨"A", [], candidate⟩ [⟨"B", [], .branch (.receive, 1) "Old" [] candidate .nil⟩]) :=
  ⟨_, .unfold .branch, rfl⟩

private theorem observed_singleton_step {before after : Endpoint} {action selected : Act}
    (known : Scoped.Local.observes before
      (.choice selected.direction selected.peer ⟨selected.label, selected.sorts, after⟩ []))
    {next : Endpoint}
    (step : Scoped.Local.ObservedStep Scoped.Local.observes action.direction action.peer action.label action.sorts
      before next) : action = selected ∧ next = after := by
  obtain ⟨_, observed, moves⟩ := step
  rw [Scoped.Local.observes_functional observed known] at moves
  obtain ⟨direction, peer, label, sorts⟩ := action
  obtain ⟨other, actor, name, payload⟩ := selected
  change Scoped.Local.Head.Step direction peer label sorts (.choice other actor ⟨name, payload, after⟩ []) next at moves
  cases moves with
  | choose member =>
    obtain ⟨rfl, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj (List.mem_singleton.mp member)
    exact ⟨rfl, rfl⟩

private theorem observed_candidate_step {action : Act} {next : Endpoint}
    (step : Scoped.Local.ObservedStep Scoped.Local.observes action.direction action.peer action.label action.sorts
      candidate next) :
    (action = aAction ∧ next = candidate) ∨
      (action = bAction ∧ next = .branch (.receive, 1) "Old" [] candidate .nil) := by
  obtain ⟨_, observed, moves⟩ := step
  rw [Scoped.Local.observes_functional observed observes_candidate] at moves
  obtain ⟨direction, peer, label, sorts⟩ := action
  change Scoped.Local.Head.Step direction peer label sorts
    (.choice .receive 2 ⟨"A", [], candidate⟩ [⟨"B", [], .branch (.receive, 1) "Old" [] candidate .nil⟩]) next at moves
  cases moves with
  | choose member =>
    rcases List.mem_cons.mp member with first | last
    · obtain ⟨rfl, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj first
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj (List.mem_singleton.mp last)
      exact .inr ⟨rfl, rfl⟩

private theorem loop_actions {path : Linear} (follows : Follows Scoped.Local.observes aLoop path)
    (index : Nat) {action : Act} (present : path.atIndex index = some action) :
    action = aAction := by
  induction index generalizing path with
  | zero | succ i ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨head, after, here, moves, continues⟩
    · rw [Path.eq_end ended] at present
      cases present
    · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := aAction) observes_loop moves
      first
      | exact Option.some.inj (present.symm.trans here)
      | exact ih continues present

private theorem expected_paths {path : Linear} (follows : Follows Scoped.Local.observes expected path) :
    path.Occurs (fun action => action.direction = .receive ∧ action.peer = 1) ∧
      ¬ path.Occurs (· = bAction) := by
  rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, stopped⟩ | ⟨head, after, here, moves, continues⟩
  · cases Scoped.Local.observes_functional stopped observes_expected
  · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := oldAction) observes_expected moves
    refine ⟨⟨0, oldAction, here, rfl, rfl⟩, ?_⟩
    intro usesB
    have branches := (Path.occurs_cons.mp (Path.eq_cons here ▸ usesB))
    rcases branches with same | ⟨index, act, seen, rfl⟩
    · exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Action.peer same)
    · exact (by decide : ("B" : String) ≠ "A") (congrArg Action.label (loop_actions continues index seen))

private theorem candidate_a_only {path : Linear} (follows : Follows Scoped.Local.observes candidate path)
    (avoidsB : ¬ path.Occurs (· = bAction))
    (index : Nat) {action : Act} (present : path.atIndex index = some action) :
    action = aAction := by
  induction index generalizing path with
  | zero | succ i ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨head, after, here, moves, continues⟩
    · rw [Path.eq_end ended] at present
      cases present
    · rcases observed_candidate_step moves with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · first
        | exact Option.some.inj (present.symm.trans here)
        | have avoids : ¬ path.tail.Occurs (· = bAction) := fun seen =>
            avoidsB ((Path.eq_cons here).symm ▸ Path.occurs_cons.mpr (.inr seen))
          exact ih continues avoids present
      · exact (avoidsB ⟨0, bAction, here, rfl⟩).elim

/-- The B branch cannot make up for dropping Old on the A loop, because
none of the expected paths contains B. -/
theorem not_subtype : ¬ Scoped.Local.Async.AsyncSubtype candidate expected := by
  intro related
  obtain ⟨inputs, prunesIn⟩ := exists_decomposition (type := expected) (by decide) (by decide) .receive
  obtain ⟨outputs, prunesOut⟩ := exists_decomposition (type := candidate) (by decide) (by decide) .send
  obtain ⟨left, right, followsLeft, followsRight, refines⟩ := related outputs prunesOut inputs prunesIn
  obtain ⟨oldOccurs, avoidsB⟩ := expected_paths (prunesIn.source_path followsRight)
  have leftOmitsB : ¬ left.Occurs (· = bAction) := fun appears =>
    avoidsB (refines.occurs_signature_forward appears)
  obtain ⟨index, action, shows, _, onOld⟩ := (refines.sameActions .receive 1).mpr oldOccurs
  have same := candidate_a_only (prunesOut.source_path followsLeft) leftOmitsB index shows
  rw [same] at onOld
  exact (by decide : (2 : Fin 3) ≠ 1) onOld

open Process.Async (TypeLive replaceEndpoint)

private abbrev Types := Scoped.Async.Configuration 3 String Unit
private abbrev Event := Scoped.Async.FifoEvent 3 String Unit

private abbrev actStep (act : Act) (before after : Endpoint) : Prop :=
  Scoped.Local.Step act.direction act.peer act.label act.sorts before after

private theorem expected_step {before after : Endpoint} {action : Act}
    (phase : before = expected ∨ before = aLoop) (move : actStep action before after) :
    (action = oldAction ∨ action = aAction) ∧ after = aLoop := by
  rcases phase with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := oldAction) observes_expected
      (Scoped.Local.observes_step_iff.mpr move)
    exact ⟨.inl rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := aAction) observes_loop
      (Scoped.Local.observes_step_iff.mpr move)
    exact ⟨.inr rfl, rfl⟩

private theorem expected_phase_after {before after : Endpoint} {trace : List Act}
    (run : Run actStep trace before after) (initial : before = expected ∨ before = aLoop) :
    after = expected ∨ after = aLoop := by
  induction run with
  | empty => exact initial
  | cons move _ ih => exact ih (.inr (expected_step initial move).2)

private theorem expected_action {before after : Endpoint} {trace : List Act} {action : Act}
    (run : Run actStep trace before after) (initial : before = expected ∨ before = aLoop)
    (member : action ∈ trace) :
    action = oldAction ∨ action = aAction := by
  induction run with
  | empty => exact (List.not_mem_nil member).elim
  | cons move _ ih =>
    obtain ⟨allowed, atLoop⟩ := expected_step initial move
    rcases List.mem_cons.mp member with rfl | later
    · exact allowed
    · exact ih (.inr atLoop) later

private theorem expected_signatures {before after : Endpoint} {trace : List Act}
    (run : Run actStep trace before after) (initial : before = expected ∨ before = aLoop)
    {peer : Fin 3} {message : String × List Unit}
    (member : message ∈ Scoped.Async.endpointMessages .receive peer trace) :
    (peer = 1 ∧ message = ("Old", [])) ∨ (peer = 2 ∧ message = ("A", [])) := by
  obtain ⟨action, present, selected⟩ := List.mem_filterMap.mp member
  rcases expected_action run initial present with rfl | rfl
  · exact .inl (by simpa [oldAction, eq_comm] using selected)
  · exact .inr (by simpa [aAction, eq_comm] using selected)

private theorem incoming_messages {state : Types} (live : TypeLive state)
    (atHole : state.endpoints 0 = expected ∨ state.endpoints 0 = aLoop)
    {channel : Cfsm.Channel 3} (receiver : channel.receiver = 0)
    {message : String × List Unit} (member : message ∈ state.queues channel) :
    (channel.sender = 1 ∧ message = ("Old", [])) ∨ (channel.sender = 2 ∧ message = ("A", [])) := by
  obtain ⟨_, _, run, covered⟩ := Scoped.Async.Configuration.queued_receive_prefix live channel
  exact expected_signatures run (receiver.symm ▸ atHole) (covered.subset member)

private theorem replacement_at_hole (types : Types) :
    (replaceEndpoint types 0 candidate).endpoints 0 = candidate := by simp [replaceEndpoint]

private theorem candidate_passive : candidate.AllGuards (fun guard => guard.1 = .receive) :=
  ⟨rfl, trivial, ⟨rfl, trivial, trivial⟩, trivial⟩

private theorem candidate_only_inputs {original after : Types} {trace : List Event}
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after) :
    ∀ action ∈ Scoped.Async.endpointTrace 0 trace, action.direction = .receive :=
  Scoped.Async.Configuration.endpointTrace_allGuards run 0 ((replacement_at_hole original).symm ▸ candidate_passive)

private theorem frozen_reference {original after : Types} {trace : List Event}
    (originalAtHole : original.endpoints 0 = expected) (live : TypeLive original)
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after) :
    ∃ reference : Types, TypeLive reference ∧ reference.endpoints 0 = expected ∧
      (∀ role, role ≠ 0 → reference.endpoints role = after.endpoints role) ∧
      ∀ channel : Cfsm.Channel 3, reference.queues channel =
        (if channel.receiver = 0 then Scoped.Async.endpointMessages .receive channel.sender
          (Scoped.Async.endpointTrace 0 trace) else []) ++ after.queues channel := by
  obtain ⟨_, residual, ran, atHole, peers, queues⟩ :=
    Scoped.Async.Configuration.replay_with_idle_receiver run (candidate_only_inputs run) rfl (replacement := original)
      (fun role outside => by simp [replaceEndpoint, outside])
  exact ⟨residual, live.after_run ran, atHole.trans originalAtHole, peers, queues⟩

private abbrev qChannel : Cfsm.Channel 3 := ⟨2, 0, by decide⟩
private abbrev pChannel : Cfsm.Channel 3 := ⟨1, 0, by decide⟩

private theorem original_loop_after_no_b {trace : List Act} {before after : Endpoint}
    (run : Run actStep trace before after) (starts : before = candidate)
    (absent : bAction ∉ trace) :
    after = candidate ∧ ∀ action ∈ trace, action = aAction := by
  induction run with
  | empty => exact ⟨starts, fun _ member => (List.not_mem_nil member).elim⟩
  | cons step _ ih =>
    rw [starts] at step
    rcases observed_candidate_step (Scoped.Local.observes_step_iff.mpr step) with
      ⟨selectsA, returns⟩ | ⟨selectsB, _⟩
    · obtain ⟨still, remains⟩ := ih returns (fun later => absent (List.mem_cons_of_mem _ later))
      refine ⟨still, fun action member => ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact selectsA
      · exact remains action later
    · exact (absent (selectsB ▸ List.mem_cons_self)).elim

private theorem candidate_avoids_b {before after : Endpoint} {tested performed : List Act}
    (test : Run actStep tested before after) (atExpected : before = expected)
    (compatible : Scoped.Async.endpointMessages .receive qChannel.sender performed <+:
      Scoped.Async.endpointMessages .receive qChannel.sender tested) :
    bAction ∉ performed := by
  intro bPresent
  have bConsumed : ("B", []) ∈ Scoped.Async.endpointMessages .receive qChannel.sender performed :=
    List.mem_filterMap.mpr ⟨bAction, bPresent, rfl⟩
  rcases expected_signatures test (.inl atExpected) (compatible.subset bConsumed) with
    ⟨sender, _⟩ | ⟨_, signature⟩
  · exact (by decide : (2 : Fin 3) ≠ 1) sender
  · exact (by decide : ("B" : String) ≠ "A") (congrArg Prod.fst signature)

private theorem candidate_remains {original after : Types} {trace : List Event}
    (originalAtHole : original.endpoints 0 = expected) (live : TypeLive original)
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after) :
    after.endpoints 0 = candidate := by
  obtain ⟨_, _, tested, covered⟩ := Scoped.Async.Configuration.passive_receive_prefix_of_live_reference
    run (candidate_only_inputs run) (reference := original) rfl
    (fun role outside => by simp [replaceEndpoint, outside]) live qChannel rfl
  exact (original_loop_after_no_b (Scoped.Async.Configuration.endpoint_run run 0) (replacement_at_hole original)
    (candidate_avoids_b tested originalAtHole ((List.prefix_append _ _).trans covered))).1

private abbrev Value (_ : Unit) := Unit
private abbrev Network := Process.Configuration 3 String Value
private abbrev Message := Process.Message String Value
private abbrev ProcEvent := Process.Event 3 String Value
private abbrev Execution := Cfsm.Execution (Process.Configuration.step (n := 3) (Label := String) (Value := Value))

private theorem loop_stays {after : Endpoint} {trace : List Act} {before : Endpoint}
    (run : Run actStep trace before after) (first : before = aLoop) : after = aLoop := by
  induction run with
  | empty => exact first
  | cons move _ ih => exact ih (expected_step (.inr first) move).2

private theorem eventual_q_send {network : Network} {types : Types}
    (typed : network.Implements types) (live : TypeLive types) (atHole : types.endpoints 0 = expected) :
    ∃ (run : Execution) (i : Nat) (message : Message),
      run.states 0 = network ∧ run.events i = some ⟨.send, qChannel, message⟩ := by
  obtain ⟨run, begins, fair⟩ := Process.Configuration.exists_fair network
  obtain ⟨erased, beginsErased, events, typedEach⟩ :=
    Process.Configuration.execution_preservation run (begins.symm ▸ typed)
  have progress := live erased beginsErased (Process.Configuration.erased_fair fair events typedEach)
  have oldWaits : Process.Async.TypeWaitsFor (erased.states 0) pChannel :=
    ⟨"Old", [], aLoop, by rw [beginsErased, atHole]; exact .selectHead⟩
  obtain ⟨k, _, old, first⟩ := progress.2 0 pChannel oldWaits
  have phase := expected_phase_after (Scoped.Async.Configuration.endpoint_run (erased.traceBefore_runs k) 0)
    (.inl (by rw [beginsErased, atHole]))
  have atLoop : (erased.states (k + 1)).endpoints 0 = aLoop :=
    (expected_step (action := ⟨.receive, 1, old.1, old.2⟩) phase (Cfsm.Execution.event_step first).1).2
  have again (i : Nat) (later : k + 1 ≤ i) : Process.Async.TypeWaitsFor (erased.states i) qChannel := by
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le later
    have still : (erased.states (k + 1 + gap)).endpoints 0 = aLoop :=
      loop_stays (Scoped.Async.Configuration.endpoint_run ((erased.suffix (k + 1)).traceBefore_runs gap) 0) atLoop
    exact ⟨"A", [], aLoop, still.symm ▸ (show Scoped.Local.Step .receive 2 "A" [] aLoop aLoop from
      .unfold .selectHead)⟩
  let bound := ((erased.states 0).queues qChannel).length
  obtain ⟨cut, _, enough⟩ := Cfsm.Execution.Live.unbounded_receives_of_continuous_wait progress qChannel
    (k + 1) again (bound + 1)
  let sent := Cfsm.channelMessages .send qChannel (erased.traceBefore cut)
  have sends : sent ≠ [] := by
    intro none
    have mass := congrArg List.length (Scoped.Async.Configuration.queue_balance (erased.traceBefore_runs cut) qChannel)
    change ((erased.states 0).queues qChannel ++ sent).length =
      (Cfsm.channelMessages .receive qChannel (erased.traceBefore cut) ++
        (erased.states cut).queues qChannel).length at mass
    rw [none, List.append_nil, List.length_append] at mass
    change bound + 1 ≤ (Cfsm.channelMessages .receive qChannel (erased.traceBefore cut)).length at enough
    omega
  have someSend : ∃ message, message ∈ sent := by
    cases parts : sent with
    | nil => exact (sends parts).elim
    | cons first _ => exact ⟨first, List.mem_cons_self⟩
  obtain ⟨signature, member⟩ := someSend
  obtain ⟨event, inTrace, picked⟩ := List.mem_filterMap.mp member
  have key : event.direction = .send ∧ event.channel = qChannel := by
    split at picked
    · assumption
    · cases picked
  obtain ⟨time, _, emitted⟩ := Cfsm.Execution.mem_traceBefore_iff.mp inTrace
  rw [events] at emitted
  obtain ⟨concrete, fires, exactEvent⟩ := Option.map_eq_some_iff.mp emitted
  have dir : concrete.direction = .send := (congrArg Cfsm.Event.direction exactEvent).trans key.1
  have channel : concrete.channel = qChannel := (congrArg Cfsm.Event.channel exactEvent).trans key.2
  obtain ⟨d, c, m⟩ := concrete
  change d = .send at dir
  change c = qChannel at channel
  subst d
  subst c
  exact ⟨run, time, m, begins, fires⟩

open Process.Async (Error MayAct WaitsFor TypeMayAct defaultMessage)

private theorem no_expected_send {program : Process.Proc (Fin 3) String Value 0}
    (typed : Process.Typed program expected) (peer : Fin 3) :
    ¬ MayAct program .send peer := by
  intro occurs
  have different (role : Fin 3) : (.receive, role) ≠ (Direction.send, peer) :=
    fun same => nomatch congrArg Prod.fst same
  have avoids : expected.AllGuards (· ≠ (.send, peer)) :=
    ⟨different 1, ⟨different 2, trivial, trivial⟩, trivial⟩
  exact TypeMayAct.not_of_allGuards avoids (occurs.typeMayAct typed)

private theorem waiting_only_for_q {program : Process.Proc (Fin 3) String Value 0}
    {peer : Fin 3} (typed : Process.Typed program candidate) (waiting : WaitsFor program peer) : peer = 2 := by
  obtain ⟨label, sorts, next, ready⟩ := waiting.type_ready typed
  rcases observed_candidate_step (action := ⟨.receive, peer, label, sorts⟩)
      (Scoped.Local.observes_step_iff.mpr ready) with ⟨a, _⟩ | ⟨b, _⟩
  · exact congrArg Action.peer a
  · exact congrArg Action.peer b

private theorem can_read_q {program : Process.Proc (Fin 3) String Value 0}
    (typed : Process.Typed program candidate) : MayAct program .receive 2 := by
  let message : Message := defaultMessage (fun _ => ()) ("A", [])
  obtain ⟨next, moves, _⟩ := typed.receive_ready (message := message)
    (show Scoped.Local.Step .receive 2 "A" [] candidate candidate from .unfold .selectHead)
  exact ⟨[], program, message, next, .empty, moves⟩

private theorem can_read_p {program : Process.Proc (Fin 3) String Value 0}
    (typed : Process.Typed program candidate) : MayAct program .receive 1 := by
  let b : Message := defaultMessage (fun _ => ()) ("B", [])
  let old : Message := defaultMessage (fun _ => ()) ("Old", [])
  obtain ⟨middle, starts, middleTyped⟩ := typed.receive_ready (message := b)
    (show Scoped.Local.Step .receive 2 "B" [] candidate (.branch (.receive, 1) "Old" [] candidate .nil) from
      .unfold (.selectTail .here))
  obtain ⟨next, finishes, _⟩ := middleTyped.receive_ready (message := old)
    (show Scoped.Local.Step .receive 1 "Old" [] (.branch (.receive, 1) "Old" [] candidate .nil) candidate from
      .selectHead)
  exact ⟨[(.receive, (2 : Fin 3), b)], middle, old, next, .cons starts .empty, finishes⟩

private theorem waiting_move {program next : Process.Proc (Fin 3) String Value 0}
    {direction : Direction} {peer other : Fin 3} {message : Message}
    (waits : WaitsFor program peer) (step : Process.Step other message direction program next) :
    direction = .receive ∧ other = peer := by
  obtain ⟨_, head⟩ := waits
  have taken := head.step_iff.mp step
  cases taken
  exact ⟨rfl, rfl⟩

private theorem peers_stay_blocked {run : Execution} {actual : Network}
    (blocked : ∀ role, Process.Terminates (actual.programs role) ∨ ∃ peer, WaitsFor (actual.programs role) peer)
    (empty : ∀ channel : Cfsm.Channel 3,
      WaitsFor (actual.programs channel.receiver) channel.sender → actual.queues channel = [])
    (samePrograms : ∀ role, role ≠ 0 → (run.states 0).programs role = actual.programs role)
    (sameQueues : ∀ channel : Cfsm.Channel 3, channel.receiver ≠ 0 → (run.states 0).queues channel = actual.queues channel)
    (passive : ∀ peer, ¬ MayAct ((run.states 0).programs 0) .send peer) :
    ∀ time (event : ProcEvent), event.subject ≠ 0 → run.events time ≠ some event := by
  have stepBlocked {time : Nat} (event : ProcEvent) (outside : event.subject ≠ 0)
      (programs : ∀ role, role ≠ 0 → (run.states time).programs role = actual.programs role)
      (queues : ∀ channel : Cfsm.Channel 3, channel.receiver ≠ 0 →
        (run.states time).queues channel = actual.queues channel)
      (fires : run.events time = some event) : False := by
    have move := Cfsm.Execution.event_step fires
    have localMove := move.1
    rw [programs event.subject outside] at localMove
    rcases blocked event.subject with done | ⟨peer, waits⟩
    · have impossible := done.step_iff.mp localMove
      cases event with
      | mk direction channel message =>
        cases direction <;> cases impossible
    · obtain ⟨receive, other⟩ := waiting_move waits localMove
      have receiver : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, receive]
      have sender : event.channel.sender = peer := by
        simpa only [Process.Event.erase, Scoped.Async.peer, receive] using other
      have waiting : WaitsFor (actual.programs event.channel.receiver) event.channel.sender := by
        rwa [← receiver, sender]
      have queued := move.2.2.1
      rw [receive] at queued
      change (run.states time).queues event.channel = event.message :: _ at queued
      rw [queues event.channel (receiver ▸ outside), empty event.channel waiting] at queued
      cases queued
  have still (time : Nat) :
      (∀ role, role ≠ 0 → (run.states time).programs role = actual.programs role) ∧
      (∀ channel : Cfsm.Channel 3, channel.receiver ≠ 0 →
        (run.states time).queues channel = actual.queues channel) := by
    induction time with
    | zero => exact ⟨samePrograms, sameQueues⟩
    | succ i ih =>
      cases fire : run.events i with
      | none =>
        have unchanged := run.follows i
        simp only [fire, Cfsm.ExecutionStep] at unchanged
        simpa only [unchanged.1] using ih
      | some event =>
        have move := Cfsm.Execution.event_step fire
        have belongs : event.subject = 0 := Classical.byContradiction (fun outside =>
          stepBlocked event outside ih.1 ih.2 fire)
        have direction : event.direction = .receive := by
          cases sent : event.direction with
          | receive => rfl
          | send =>
            have can := MayAct.of_network_step move
            rw [belongs, sent] at can
            exact (passive _ (MayAct.before_run (run.traceBefore_runs i) can)).elim
        have receiver : event.channel.receiver = 0 := by
          simpa only [Cfsm.Event.subject, direction] using belongs
        refine ⟨fun role other => (move.2.1 role (belongs.symm ▸ other)).trans (ih.1 role other), ?_⟩
        intro channel outside
        have distinct : channel ≠ event.channel := fun eq => outside (eq.symm ▸ receiver)
        exact (move.2.2.2 channel distinct).trans (ih.2 channel outside)
  intro time event outside fire
  exact stepBlocked event outside (still time).1 (still time).2 fire

private theorem channel_same {first last : Cfsm.Channel 3}
    (sender : first.sender = last.sender) (receiver : first.receiver = last.receiver) : first = last := by
  cases first
  cases last
  congr

private theorem no_error_at_cut {actual : Network} {after reference : Types}
    (typed : actual.Implements after) (atCandidate : after.endpoints 0 = candidate)
    (live : TypeLive reference) (atExpected : reference.endpoints 0 = expected)
    (peers : ∀ role, role ≠ 0 → reference.endpoints role = after.endpoints role)
    (queues : ∀ channel : Cfsm.Channel 3, channel.receiver ≠ 0 → reference.queues channel = after.queues channel)
    (supplies : ∀ (channel : Cfsm.Channel 3) (message : String × List Unit),
      message ∈ after.queues channel → message ∈ reference.queues channel)
    (separate : ∀ role, Scoped.Global.peersDistinct role (reference.endpoints role)) : ¬ Error actual := by
  let refProgram : Process.Proc (Fin 3) String Value 0 := Process.characteristic (fun _ => ()) expected
  let refNetwork : Network :=
    ⟨fun role => if role = 0 then refProgram else actual.programs role,
      fun channel => if channel.receiver = 0 then
        (reference.queues channel).map (defaultMessage (fun _ => ())) else actual.queues channel⟩
  have refPrograms (role : Fin 3) (outside : role ≠ 0) :
      refNetwork.programs role = actual.programs role := by simp [refNetwork, outside]
  have refQueues (channel : Cfsm.Channel 3) (outside : channel.receiver ≠ 0) :
      refNetwork.queues channel = actual.queues channel := by simp [refNetwork, outside]
  have implements : refNetwork.Implements reference := by
    constructor
    · intro role
      by_cases active : role = 0
      · subst role
        simpa [refNetwork, refProgram, atExpected] using Process.characteristic_typed (Value := Value) (fun _ => ()) expected
      · rw [refPrograms role active, peers role active]
        exact typed.1 role
    · intro channel
      by_cases active : channel.receiver = 0
      · have concrete : refNetwork.queues channel =
            Process.Async.defaultQueues (Value := Value) (fun _ => ()) reference channel := by
          simp [refNetwork, Process.Async.defaultQueues, active]
        rw [concrete]
        exact Process.Async.erase_defaultQueues (Value := Value) (fun _ => ()) reference channel
      · rw [refQueues channel active, typed.2 channel, queues channel active]
  have canSendQ := eventual_q_send implements live atExpected
  have passive (peer : Fin 3) : ¬ MayAct (refNetwork.programs 0) .send peer :=
    no_expected_send (atExpected ▸ implements.1 0) peer
  have noneReference : ¬ Error refNetwork := fun error =>
    live.noReachableError implements separate ⟨[], refNetwork, .empty, error⟩
  have readOriginal (channel : Cfsm.Channel 3) (receiver : channel.receiver = 0) (message : Message)
      (member : message ∈ actual.queues channel) :
      (channel.sender = 1 ∧ message.erase = ("Old", [])) ∨
        (channel.sender = 2 ∧ message.erase = ("A", [])) := by
    apply incoming_messages live (.inl atExpected) receiver
    apply supplies channel
    rw [← typed.2 channel]
    exact List.mem_map_of_mem member
  have candidateTyped : Process.Typed (actual.programs 0) candidate := atCandidate ▸ typed.1 0
  intro error
  cases error with
  | mismatch channel message rest buffered waits refused =>
    by_cases receiver : channel.receiver = 0
    · have sender : channel.sender = 2 := waiting_only_for_q candidateTyped (receiver ▸ waits)
      have isQ : channel = qChannel := channel_same sender receiver
      subst channel
      have member : message ∈ actual.queues qChannel := by rw [buffered]; exact List.mem_cons_self
      obtain contradiction | ⟨_, signature⟩ := readOriginal qChannel rfl message member
      · exact (by decide : (2 : Fin 3) ≠ 1) contradiction.1
      · have first : message.label = "A" := congrArg Prod.fst signature
        have second : message.sorts = [] := congrArg Prod.snd signature
        have ready : Scoped.Local.Step .receive 2 message.label message.sorts candidate candidate := by
          rw [first, second]
          exact .unfold .selectHead
        obtain ⟨after, moves, _⟩ := candidateTyped.receive_ready ready
        exact refused after moves
    · refine noneReference (.mismatch channel message rest ?_ ?_ ?_)
      · rwa [refQueues channel receiver]
      · rwa [refPrograms channel.receiver receiver]
      · simpa only [refPrograms channel.receiver receiver] using refused
  | orphan channel queued absent =>
    by_cases receiver : channel.receiver = 0
    · cases contents : actual.queues channel with
      | nil => exact queued contents
      | cons message rest =>
        have member : message ∈ actual.queues channel := by rw [contents]; exact List.mem_cons_self
        apply absent
        rcases readOriginal channel receiver message member with ⟨sender, _⟩ | ⟨sender, _⟩
        · simpa only [receiver, sender] using can_read_p candidateTyped
        · simpa only [receiver, sender] using can_read_q candidateTyped
    · refine noneReference (.orphan channel ?_ ?_)
      · rwa [refQueues channel receiver]
      · simpa only [refPrograms channel.receiver receiver] using absent
  | starvation channel waiting empty absent =>
    by_cases receiver : channel.receiver = 0
    · have sender : channel.sender = 2 := waiting_only_for_q candidateTyped (receiver ▸ waiting)
      have isQ : channel = qChannel := channel_same sender receiver
      subst channel
      obtain ⟨run, time, message, begins, fires⟩ := canSendQ
      have acting : MayAct ((run.states time).programs 2) .send 0 :=
        MayAct.of_network_step (Cfsm.Execution.event_step fires)
      have sinceStart := MayAct.before_run (run.traceBefore_runs time) acting
      rw [begins, refPrograms 2 (by decide)] at sinceStart
      exact absent sinceStart
    · refine noneReference (.starvation channel ?_ ?_ ?_)
      · rwa [refPrograms channel.receiver receiver]
      · rwa [refQueues channel receiver]
      · by_cases sender : channel.sender = 0
        · simpa only [sender] using passive channel.receiver
        · simpa only [refPrograms channel.sender sender] using absent
  | deadlock blocked _ empty =>
    obtain ⟨run, time, message, begins, emits⟩ := canSendQ
    have none := peers_stay_blocked (run := run) blocked empty
      (fun role outside => by rw [begins, refPrograms role outside])
      (fun channel outside => by rw [begins, refQueues channel outside])
      (fun peer => by rw [begins]; exact passive peer)
    exact none time ⟨.send, qChannel, message⟩ (by change (2 : Fin 3) ≠ 0; decide) emits

private theorem distinct_after_run {before after : Endpoint} {trace : List Act} {role : Fin 3}
    (run : Run actStep trace before after) (valid : Scoped.Global.peersDistinct role before) :
    Scoped.Global.peersDistinct role after := by
  induction run with
  | empty => exact valid
  | cons step _ ih => exact ih (Scoped.Global.peersDistinct_step valid step).2

/-- Every accepting context is free of the current finite communication
errors after replacement by the candidate. The Old message may remain
queued forever, although the B branch makes its input locally reachable. -/
theorem safe_replacement (context : Process.Sync.Context 3 String Value)
    (hole : context.hole = 0) (queues : Cfsm.Queues 3 Message) :
    Process.Async.SafeReplacementAt context queues candidate expected := by
  intro accepts program typed
  rintro ⟨trace, actual, ran, error⟩
  obtain ⟨_, endpoints, target, valid, live, peerTypes⟩ := accepts
  let original : Types := ⟨endpoints, fun channel => (queues channel).map Process.Message.erase⟩
  have atExpected : original.endpoints 0 = expected := hole ▸ target
  have beforeTyped : (⟨context.plug program, queues⟩ : Network).Implements (replaceEndpoint original 0 candidate) := by
    refine ⟨?_, fun _ => rfl⟩
    intro role
    by_cases here : role = 0
    · subst role
      simpa [Process.Sync.Context.plug, hole, replaceEndpoint] using typed
    · have other : role ≠ context.hole := hole.symm ▸ here
      simpa [Process.Sync.Context.plug, replaceEndpoint, original, here, other] using peerTypes role other
  obtain ⟨after, typeRun, typedAfter⟩ := Process.Configuration.run_preservation ran beforeTyped
  have candidateAt := candidate_remains atExpected live typeRun
  obtain ⟨reference, liveRef, expectedAt, peers, queueShape⟩ := frozen_reference atExpected live typeRun
  apply no_error_at_cut typedAfter candidateAt liveRef expectedAt peers ?_ ?_ ?_ error
  · intro channel outside
    simp only [queueShape channel, ite_eq_right outside, List.nil_append]
  · intro channel message member
    rw [queueShape channel]
    exact List.mem_append_right _ member
  · intro role
    by_cases here : role = 0
    · subst role
      rw [expectedAt]
      exact ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩
    · rw [peers role here]
      apply distinct_after_run (Scoped.Async.Configuration.endpoint_run typeRun role)
      simpa [replaceEndpoint, original, here] using (valid role).2.2

private theorem expected_peers : Scoped.Global.peersDistinct (0 : Fin 3) expected :=
  ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩

/-- Guarded, label-deterministic endpoints with distinct peers can
disagree on asynchronous subtyping while passing every finite-error
replacement test in a live accepting context. -/
theorem finite_error_completeness_fails :
    ∃ candidate expected : Endpoint,
      (candidate.guarded ∧ candidate.distinctLabels ∧ Scoped.Global.peersDistinct (0 : Fin 3) candidate) ∧
      (expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct (0 : Fin 3) expected) ∧
      (∃ context : Process.Sync.Context 3 String Value, context.hole = 0 ∧
        Process.Async.Accepts context Cfsm.emptyQueues expected) ∧
      ¬ Scoped.Local.Async.AsyncSubtype candidate expected ∧
      ∀ (context : Process.Sync.Context 3 String Value), context.hole = 0 →
        ∀ queues : Cfsm.Queues 3 Message, Process.Async.SafeReplacementAt context queues candidate expected := by
  have validCandidate : Scoped.Global.peersDistinct (0 : Fin 3) candidate :=
    ⟨by decide, trivial, ⟨by decide, trivial, trivial⟩, trivial⟩
  exact ⟨candidate, expected, ⟨by decide, by decide, validCandidate⟩, ⟨by decide, by decide, expected_peers⟩,
    Process.Async.exists_characteristic_fifo_context (fun _ => ()) (by decide) (by decide) expected_peers,
    not_subtype, safe_replacement⟩

private def allA : Linear := ⟨fun _ => some aAction, fun _ ended => nomatch ended⟩

private theorem allA_cons : Path.cons aAction allA = allA := by
  apply Path.ext
  funext index
  cases index <;> rfl

private theorem loop_path_unique {path : Linear}
    (follows : Follows Scoped.Local.observes aLoop path) : path = allA := by
  apply Path.ext
  funext index
  induction index generalizing path with
  | zero | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, stopped⟩ |
      ⟨action, after, here, moves, continues⟩
    · cases Scoped.Local.observes_functional stopped observes_loop
    · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := aAction) observes_loop moves
      first | exact here | exact ih continues

private theorem expected_path_unique {path : Linear}
    (follows : Follows Scoped.Local.observes expected path) : path = .cons oldAction allA := by
  rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, stopped⟩ |
    ⟨action, after, here, moves, continues⟩
  · cases Scoped.Local.observes_functional stopped observes_expected
  · obtain ⟨rfl, rfl⟩ := observed_singleton_step (selected := oldAction) observes_expected moves
    exact (Path.eq_cons here).trans (congrArg (Path.cons oldAction) (loop_path_unique continues))

private theorem allA_follows : Follows Scoped.Local.observes candidate allA := by
  apply Follows.coinduct Scoped.Local.observes
    (fun state path => state = candidate ∧ path = allA) ?_ _ _ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact .inr ⟨aAction, candidate, rfl, ⟨_, observes_candidate, .choose List.mem_cons_self⟩, rfl, rfl⟩

private theorem terminal_loss : TerminalFailure allA (.cons oldAction allA) := by
  have lost : ¬ SameActions allA (.cons oldAction allA) := by
    intro same
    obtain ⟨i, action, seen, _, peer⟩ := (same .receive 1).mpr ⟨0, oldAction, rfl, rfl, rfl⟩
    have equal : aAction = action := Option.some.inj seen
    exact (by decide : (2 : Fin 3) ≠ 1) ((congrArg Action.peer equal).trans peer)
  have failed : TerminalFailure (.cons aAction allA) (.prepend [oldAction] (.cons aAction allA)) :=
    .lostAction _ _ _ _ (by
      intro prior member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rfl, by decide⟩) (by simp) (by simpa using lost)
  simpa only [Path.prepend_cons, Path.prepend_nil, allA_cons] using failed

/-- A pair of maximal paths in refuting prunings loses the pending input
immediately, yet no accepting characteristic FIFO context detects a finite
error after replacement. -/
theorem lost_action_without_finite_fifo_error :
    (∃ output, Prunes .send Scoped.Local.observes candidate output ∧
      ∃ input, Prunes .receive Scoped.Local.observes expected input ∧
        Follows Tree.observes output allA ∧ Follows Tree.observes input (.cons oldAction allA) ∧
        TerminalFailure allA (.cons oldAction allA) ∧
        ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
          ¬ Refines first last) ∧
    (∃ context : Process.Sync.Context 3 String Value, context.hole = 0 ∧
      Process.Async.Accepts context Cfsm.emptyQueues expected) ∧
    ∀ (context : Process.Sync.Context 3 String Value), context.hole = 0 →
      ∀ queues : Cfsm.Queues 3 Message, Process.Async.SafeReplacementAt context queues candidate expected := by
  obtain ⟨output, out, input, inp, rejects⟩ := AsyncSub.not_iff.mp not_subtype
  obtain ⟨path, follows⟩ := Tree.exists_path input
  have equal := expected_path_unique (inp.source_path follows)
  have stays := out.retained_path Scoped.Local.observes_functional allA_follows (by
    rintro ⟨index, action, seen, direction⟩
    have equal : aAction = action := Option.some.inj seen
    subst action
    cases direction)
  exact ⟨⟨output, out, input, inp, stays, equal ▸ follows, terminal_loss, rejects⟩,
    Process.Async.exists_characteristic_fifo_context (fun _ => ()) (by decide) (by decide) expected_peers,
    safe_replacement⟩

private theorem queued_old_witness :
    ∃ (original after : Types) (trace : List Event), original.endpoints 0 = expected ∧
      Process.Async.ValidEndpoints original.endpoints ∧ TypeLive original ∧
      (∀ channel, original.queues channel = []) ∧
      Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after ∧
      after.queues pChannel = [("Old", [])] := by
  obtain ⟨global, encoded⟩ := Scoped.Global.characteristic_defined 0 expected_peers
  obtain ⟨ends, atHole, projected, aligned⟩ :=
    Scoped.Global.characteristic_configuration encoded (by decide) (by decide)
  let original : Types := .initial ends
  let replaced := replaceEndpoint original 0 candidate
  have valid : Process.Async.ValidEndpoints ends := fun role =>
    Scoped.Global.characteristicEndpoint_valid (by decide) (by decide) expected_peers (projected role)
  have live : TypeLive original := Scoped.Global.characteristic_live encoded (by decide) (by decide) aligned
  have peers : Scoped.Global.CharacteristicPeers 0 expected replaced.endpoints := by
    intro role outside
    simpa [replaced, replaceEndpoint, original, Scoped.Async.Configuration.initial, outside] using projected role
  have test : Run Scoped.Global.localStep [(.receive, 1, "Old", [])] expected aLoop :=
    .cons .selectHead .empty
  have own : Run Scoped.Global.localStep [] candidate candidate := .empty
  obtain ⟨trace, after, runs, _, _, queues⟩ :=
    Scoped.Global.characteristic_fifo_defer_pending_inputs expected_peers (replacement_at_hole original)
      peers test own (pending := [oldAction]) (.empty _) (by simp [oldAction])
  refine ⟨original, after, trace, atHole, valid, live, fun _ => rfl, runs, ?_⟩
  rw [queues pChannel, ite_eq_left (show pChannel.receiver = 0 from rfl)]
  rfl

private theorem never_receives_old {original after : Types} {trace : List Event}
    (atHole : original.endpoints 0 = expected) (live : TypeLive original)
    (finiteRun : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after)
    {run : Cfsm.Execution (Scoped.Async.Configuration.step (n := 3) (Label := String) (SortName := Unit))}
    (begins : run.states 0 = after) (time : Nat) (message : String × List Unit) :
    run.events time ≠ some ⟨.receive, pChannel, message⟩ := by
  apply Scoped.Async.Configuration.no_receive_from_cut_of_passive_bound finiteRun
    ((replacement_at_hole original).symm ▸ candidate_passive) (reference := original) rfl
    (fun role outside => by simp [replaceEndpoint, outside]) live pChannel rfl
    ?_ run begins time message
  intro performed next localRun compatible
  obtain ⟨_, _, test, covers⟩ := compatible qChannel rfl
  have receivesOnlyA := (original_loop_after_no_b localRun (replacement_at_hole original)
    (candidate_avoids_b test atHole covers)).2
  have noOld : Scoped.Async.endpointMessages .receive pChannel.sender performed = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro signature present
    obtain ⟨action, member, picked⟩ := List.mem_filterMap.mp present
    have selected := receivesOnlyA action member
    subst action
    cases picked
  rw [noOld]
  exact Nat.zero_le _

/-- Replacing the expected type can leave Old permanently queued in a
characteristic FIFO environment with empty initial queues. -/
theorem does_not_preserve_type_liveness : ¬ Process.Async.PreservesTypeLive 0 candidate expected := by
  intro preserves
  obtain ⟨original, after, _, atHole, valid, live, empty, finiteRun, queued⟩ := queued_old_witness
  have liveAfter := (preserves original atHole valid (fun channel _ => empty channel) live).after_run finiteRun
  obtain ⟨run, begins, fair⟩ := Scoped.Async.Configuration.exists_fair after
  obtain ⟨time, _, receives⟩ := (liveAfter run begins fair).1 0 pChannel ("Old", []) [] (begins.symm ▸ queued)
  exact never_receives_old atHole live finiteRun begins time _ receives

/-- Some live accepting context loses fair process liveness after replacing
the expected process by a well-typed candidate. Both start with empty queues. -/
theorem exists_process_liveness_failure :
    ∃ (context : Process.Sync.Context 3 String Value) (program : Process.Proc (Fin 3) String Value 0),
      context.hole = 0 ∧ Process.Async.Accepts context Cfsm.emptyQueues expected ∧
      Process.Typed program candidate ∧
      ¬ Process.Async.ProcessLive ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨original, after, _, atHole, valid, live, empty, typeRun, queued⟩ := queued_old_witness
  let value : ∀ sort, Value sort := fun _ => ()
  have initialQueues : Process.Async.defaultQueues value original = Cfsm.emptyQueues := by
    funext channel
    simp [Process.Async.defaultQueues, empty channel, Cfsm.emptyQueues]
  have failure := Process.Async.exists_nonlive_replacement_of_undelivered_head value valid live
    (fun channel _ => empty channel) typeRun queued
    (fun continuation begins _ time => never_receives_old atHole live typeRun begins time _)
  simpa only [initialQueues, atHole] using failure

/-- Finite-error safety and fair liveness give different replacement
judgements in the very same accepting context. -/
theorem finite_error_safety_without_live_replacement :
    ∃ context : Process.Sync.Context 3 String Value, context.hole = 0 ∧
      Process.Async.SafeReplacementAt context Cfsm.emptyQueues candidate expected ∧
      ¬ Process.Async.LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  obtain ⟨context, program, hole, accepts, typed, fails⟩ := exists_process_liveness_failure
  exact ⟨context, hole, safe_replacement context hole _, fun preserves => fails (preserves accepts program typed)⟩

end Mpst.Examples.BranchAbsence
