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

private theorem incoming_messages {state : Types} (live : TypeLive state)
    (atHole : state.endpoints 0 = expected ∨ state.endpoints 0 = aLoop)
    {channel : Cfsm.Channel 3} (receiver : channel.receiver = 0)
    {message : String × List Unit} (member : message ∈ state.queues channel) :
    (channel.sender = 1 ∧ message = ("Old", [])) ∨ (channel.sender = 2 ∧ message = ("A", [])) := by
  obtain ⟨run, begins, fair⟩ := Scoped.Async.Configuration.exists_fair state
  obtain ⟨time, queued⟩ := Cfsm.Execution.Drains.initial_queue_prefix (run := run)
    (queues := Scoped.Async.Configuration.queues) (live run begins fair).1 (fun move => move.2.2) channel
  have received := queued.subset (begins.symm ▸ member)
  obtain ⟨event, inTrace, recorded⟩ := List.mem_filterMap.mp received
  have exactEvent : event = (⟨.receive, channel, message⟩ : Event) := by
    obtain ⟨direction, actualChannel, payload⟩ := event
    change (if direction = .receive ∧ actualChannel = channel then some payload else none) = some message at recorded
    split at recorded
    · next matchesChannel =>
      obtain ⟨rfl, rfl⟩ := matchesChannel
      obtain rfl := Option.some.inj recorded
      rfl
    · cases recorded
  subst event
  obtain ⟨stepIndex, _, fires⟩ := Cfsm.Execution.mem_traceBefore_iff.mp inTrace
  have ready := expected_phase_after
    (Scoped.Async.Configuration.endpoint_run (run.traceBefore_runs stepIndex) 0) (begins.symm ▸ atHole)
  have moves := (Cfsm.Execution.event_step fires).1
  have consuming : actStep ⟨.receive, channel.sender, message.1, message.2⟩
      ((run.states stepIndex).endpoints 0) ((run.states (stepIndex + 1)).endpoints 0) := by
    simpa only [Cfsm.Event.subject, receiver, Scoped.Async.EndpointStep, Scoped.Async.peer, actStep] using moves
  rcases (expected_step ready consuming).1 with earlier | later
  · exact .inl ⟨congrArg Action.peer earlier,
      Prod.ext (congrArg Action.label earlier) (congrArg Action.sorts earlier)⟩
  · exact .inr ⟨congrArg Action.peer later,
      Prod.ext (congrArg Action.label later) (congrArg Action.sorts later)⟩

private theorem inputs_along {before after : Endpoint} {trace : List Act}
    (run : Run actStep trace before after) (receives : before.AllGuards (fun guard => guard.1 = .receive)) :
    ∀ action ∈ trace, action.direction = .receive := by
  induction run with
  | empty => exact fun _ absent => (List.not_mem_nil absent).elim
  | cons step _ ih =>
    have ready := Scoped.Local.Step.allGuards step receives
    intro action member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ready.1
    · exact ih ready.2 action rest

private theorem replacement_at_hole (types : Types) :
    (replaceEndpoint types 0 candidate).endpoints 0 = candidate := by simp [replaceEndpoint]

private theorem frozen_reference {original after : Types} {trace : List Event}
    (originalAtHole : original.endpoints 0 = expected) (live : TypeLive original)
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after) :
    ∃ reference : Types, TypeLive reference ∧ reference.endpoints 0 = expected ∧
      (∀ role, role ≠ 0 → reference.endpoints role = after.endpoints role) ∧
      ∀ channel : Cfsm.Channel 3, reference.queues channel =
        (if channel.receiver = 0 then Scoped.Async.endpointMessages .receive channel.sender
          (Scoped.Async.endpointTrace 0 trace) else []) ++ after.queues channel := by
  have passive : candidate.AllGuards (fun guard => guard.1 = .receive) :=
    ⟨rfl, trivial, ⟨rfl, trivial, trivial⟩, trivial⟩
  have onlyInputs := inputs_along (Scoped.Async.Configuration.endpoint_run run 0)
    ((replacement_at_hole original).symm ▸ passive)
  obtain ⟨_, residual, ran, atHole, peers, queues⟩ :=
    Scoped.Async.Configuration.replay_with_idle_receiver run onlyInputs rfl (replacement := original)
      (fun role outside => by simp [replaceEndpoint, outside])
  exact ⟨residual, live.after_run ran, atHole.trans originalAtHole, peers, queues⟩

private abbrev qChannel : Cfsm.Channel 3 := ⟨2, 0, by decide⟩
private abbrev pChannel : Cfsm.Channel 3 := ⟨1, 0, by decide⟩

private theorem original_loop_after_no_b {trace : List Act} {before after : Endpoint}
    (run : Run actStep trace before after) (starts : before = candidate)
    (absent : bAction ∉ trace) : after = candidate := by
  induction run with
  | empty => exact starts
  | cons step _ ih =>
    rw [starts] at step
    rcases observed_candidate_step (Scoped.Local.observes_step_iff.mpr step) with
      ⟨_, returns⟩ | ⟨different, _⟩
    · exact ih returns (fun later => absent (List.mem_cons_of_mem _ later))
    · exact (absent (different ▸ List.mem_cons_self)).elim

private theorem candidate_remains {original after : Types} {trace : List Event}
    (originalAtHole : original.endpoints 0 = expected) (live : TypeLive original)
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original 0 candidate) after) :
    after.endpoints 0 = candidate := by
  obtain ⟨reference, liveReference, atHole, _, queues⟩ := frozen_reference originalAtHole live run
  apply original_loop_after_no_b (Scoped.Async.Configuration.endpoint_run run 0) (replacement_at_hole original)
  intro bPresent
  have bQueued : ("B", []) ∈ reference.queues qChannel := by
    rw [queues qChannel, ite_eq_left (show qChannel.receiver = 0 from rfl)]
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨bAction, bPresent, rfl⟩
  rcases incoming_messages liveReference (.inl atHole) rfl bQueued with ⟨sender, _⟩ | ⟨_, signature⟩
  · exact (by decide : (2 : Fin 3) ≠ 1) sender
  · exact (by decide : ("B" : String) ≠ "A") (congrArg Prod.fst signature)

end Mpst.Examples.BranchAbsence
