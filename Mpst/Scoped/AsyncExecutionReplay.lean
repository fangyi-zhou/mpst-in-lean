import Mpst.Scoped.AsyncFiniteReplay

namespace Mpst.Scoped.Async

open Local.Async (Action Path Refines)

variable {n : Nat} {Label SortName : Type}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private theorem endpointTrace_before_selected {run : Exec} {role : Fin n} {start index : Nat} {event : Fifo}
    (selected : run.nextSelected (fun action => action.subject = role) start = some (index, event)) :
    endpointTrace role (run.traceBefore index) = endpointTrace role (run.traceBefore start) := by
  obtain ⟨bounds, _, _, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
  obtain ⟨gap, atIndex⟩ := Nat.exists_eq_add_of_le bounds
  have idle : endpointTrace role ((run.suffix start).traceBefore gap) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro action present
    obtain ⟨next, dispatched, shows⟩ := List.mem_filterMap.mp present
    obtain ⟨i, before, available⟩ := Cfsm.Execution.mem_traceBefore_iff.mp dispatched
    have emits : run.events (start + i) = some next := available
    have earlier : start + i < index := atIndex ▸ Nat.add_lt_add_left before start
    have different := earliest (start + i) (Nat.le_add_right _ _) earlier next emits
    simp [different] at shows
  rw [atIndex, Cfsm.Execution.traceBefore_add, endpointTrace_append, idle, List.append_nil]

/-- A finite prefix of a participant's executed path ends at a finite
execution cut. The projected trace at that cut has exactly this prefix,
and the path from the cut is the supplied suffix. -/
theorem endpointPath_prefix_cut {run : Exec} {role : Fin n} {start : Nat}
    {actions : List Act} {tail : Path Act}
    (exposes : endpointPath run role start = Path.prepend actions tail) :
    ∃ time, start ≤ time ∧
      endpointTrace role (run.traceBefore time) = endpointTrace role (run.traceBefore start) ++ actions ∧
      endpointPath run role time = tail := by
  induction actions generalizing start with
  | nil => exact ⟨start, Nat.le_refl _, (List.append_nil _).symm, exposes⟩
  | cons action rest ih =>
    cases selection : run.nextSelected (fun event => event.subject = role) start with
    | none =>
      have stopped := endpointPath_ended_iff.mpr selection
      have starts : (endpointPath run role start).atIndex 0 = some action :=
        congrArg (·.atIndex 0) exposes
      cases stopped.symm.trans starts
    | some choice =>
      obtain ⟨index, event⟩ := choice
      obtain ⟨later, fires, active, _⟩ := Cfsm.Execution.nextSelected_spec selection
      obtain ⟨head, _, suffix⟩ := endpointPath_step selection
      have first : endpointAction event = action :=
        Option.some.inj (head.symm.trans (congrArg (·.atIndex 0) exposes))
      have moves : endpointPath run role (index + 1) = Path.prepend rest tail := by
        have same := suffix.symm.trans (congrArg Path.tail exposes)
        simpa only [Path.prepend_cons, Path.cons_tail] using same
      obtain ⟨time, reached, inspected, remaining⟩ := ih moves
      have through : endpointTrace role (run.traceBefore (index + 1)) =
          endpointTrace role (run.traceBefore start) ++ [action] := by
        rw [Cfsm.Execution.traceBefore_succ, fires, endpointTrace_append, endpointTrace_before_selected selection]
        simp only [Option.toList_some, endpointTrace, List.filterMap_cons, List.filterMap_nil, active, ite_true, first]
      refine ⟨time, Nat.le_trans later (Nat.le_trans (Nat.le_succ _) reached), ?_, remaining⟩
      rw [inspected, through, List.append_assoc, List.singleton_append]

private theorem first_selected {run : Exec} {role : Fin n} {start index : Nat} {event : Fifo}
    (later : start ≤ index) (fires : run.events index = some event) (active : event.subject = role)
    (earliest : ∀ i, start ≤ i → i < index → ∀ other, run.events i = some other → other.subject ≠ role) :
    run.nextSelected (fun action => action.subject = role) start = some (index, event) := by
  cases picked : run.nextSelected (fun action => action.subject = role) start with
  | none =>
    exact ((Cfsm.Execution.nextSelected_none_iff _ _ _).mp picked index later event fires active).elim
  | some pair =>
    obtain ⟨time, other⟩ := pair
    obtain ⟨begins, emits, belongs, first⟩ := Cfsm.Execution.nextSelected_spec picked
    have same : time = index := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun after => first index later after event fires active)
      · exact Nat.le_of_not_gt (fun before => earliest time begins before other emits belongs)
    subst time
    cases Option.some.inj (fires.symm.trans emits)
    rfl

private theorem endpointPath_cons_selected {run : Exec} {role : Fin n} {start index : Nat} {event : Fifo}
    (selected : run.nextSelected (fun action => action.subject = role) start = some (index, event)) :
    endpointPath run role start = Path.cons (endpointAction event) (endpointPath run role (index + 1)) := by
  obtain ⟨visible, _, sameTail⟩ := endpointPath_step selected
  exact (Path.eq_cons visible).trans (congrArg (Path.cons (endpointAction event)) sameTail)

private theorem endpointPath_skip_idle (run : Exec) (role : Fin n) (index : Nat)
    (idle : ∀ event, run.events index = some event → event.subject ≠ role) :
    endpointPath run role index = endpointPath run role (index + 1) := by
  cases selected : run.nextSelected (fun action => action.subject = role) index with
  | none =>
    have absent := (Cfsm.Execution.nextSelected_none_iff _ _ _).mp selected
    have later := (Cfsm.Execution.nextSelected_none_iff run (fun event => event.subject = role) (index + 1)).mpr
      (fun time after event fired => absent time (Nat.le_trans (Nat.le_succ _) after) event fired)
    rw [Path.eq_end (endpointPath_ended_iff.mpr selected), Path.eq_end (endpointPath_ended_iff.mpr later)]
  | some pair =>
    obtain ⟨time, event⟩ := pair
    obtain ⟨later, fires, active, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
    have after : index + 1 ≤ time := by
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_le_of_ne later (fun same => idle event (same.symm ▸ fires) active)
    have next := first_selected after fires active
      (fun i fromStart => earliest i (Nat.le_trans (Nat.le_succ _) fromStart))
    exact (endpointPath_cons_selected selected).trans (endpointPath_cons_selected next).symm

private theorem endpointPath_prepend_event (run : Exec) (role : Fin n) (index : Nat) :
    endpointPath run role index =
      Path.prepend (endpointTrace role (run.events index).toList) (endpointPath run role (index + 1)) := by
  cases fired : run.events index with
  | none =>
    exact endpointPath_skip_idle run role index (fun _ move => by rw [fired] at move; cases move)
  | some event =>
    by_cases active : event.subject = role
    · have picked := first_selected (Nat.le_refl index) fired active
        (fun _ later before => (Nat.not_lt_of_ge later before).elim)
      simpa only [Option.toList_some, endpointTrace, List.filterMap_cons, active, ite_true, List.filterMap_nil,
        Path.prepend_cons, Path.prepend_nil] using endpointPath_cons_selected picked
    · have idle (other : Fifo) (same : run.events index = some other) : other.subject ≠ role :=
        Option.some.inj (fired.symm.trans same) ▸ active
      simpa only [Option.toList_some, endpointTrace, List.filterMap_cons, ite_eq_right active, List.filterMap_nil,
        Path.prepend_nil] using endpointPath_skip_idle run role index idle

theorem endpointPath_head_of_fired {run : Exec} {role : Fin n} {index : Nat} {event : Fifo}
    (fired : run.events index = some event) (active : event.subject = role) :
    (endpointPath run role index).atIndex 0 = some (endpointAction event) := by
  have selected := first_selected (Nat.le_refl index) fired active
    (fun _ later before => (Nat.not_lt_of_ge later before).elim)
  exact (endpointPath_step selected).1

private theorem endpointSelection_suffix (run : Exec) (role : Fin n) (start time : Nat) :
    (run.suffix start).nextSelected (fun event => event.subject = role) time =
      (run.nextSelected (fun event => event.subject = role) (start + time)).map
        (fun (index, event) => (index - start, event)) := by
  cases selected : run.nextSelected (fun event => event.subject = role) (start + time) with
  | none =>
    apply (Cfsm.Execution.nextSelected_none_iff _ _ _).mpr
    have idle := (Cfsm.Execution.nextSelected_none_iff _ _ _).mp selected
    exact fun i after event fired => idle (start + i) (Nat.add_le_add_left after _) event fired
  | some found =>
    obtain ⟨index, event⟩ := found
    obtain ⟨bound, fired, active, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
    have atEnd : start + (index - start) = index := by omega
    have occurs : (run.suffix start).events (index - start) = some event := by
      simpa only [Cfsm.Execution.suffix, atEnd] using fired
    exact first_selected (by omega) occurs active
      (fun i after earlier other emits => earliest (start + i) (by omega) (by omega) other emits)

/-- Restricting the global execution to a suffix also restricts each
participant's executed path to that suffix. -/
theorem endpointPath_suffix (run : Exec) (role : Fin n) (start time : Nat) :
    endpointPath (run.suffix start) role time = endpointPath run role (start + time) := by
  apply Path.ext
  funext position
  induction position generalizing time with
  | zero =>
    have paired := endpointSelection_suffix run role start time
    cases selected : run.nextSelected (fun event => event.subject = role) (start + time) with
    | none =>
      rw [selected] at paired
      exact (endpointPath_ended_iff.mpr paired).trans (endpointPath_ended_iff.mpr selected).symm
    | some found =>
      obtain ⟨index, event⟩ := found
      rw [selected] at paired
      exact (endpointPath_step paired).1.trans (endpointPath_step selected).1.symm
  | succ position ih =>
    have paired := endpointSelection_suffix run role start time
    cases selected : run.nextSelected (fun event => event.subject = role) (start + time) with
    | none =>
      rw [selected] at paired
      rw [Path.eq_end (endpointPath_ended_iff.mpr paired), Path.eq_end (endpointPath_ended_iff.mpr selected)]
    | some found =>
      obtain ⟨index, event⟩ := found
      rw [selected] at paired
      have bounds := (Cfsm.Execution.nextSelected_spec selected).1
      have atEnd : start + (index - start) = index := by omega
      rw [endpointPath_cons_selected paired, endpointPath_cons_selected selected]
      change (endpointPath (run.suffix start) role (index - start + 1)).atIndex position =
        (endpointPath run role (index + 1)).atIndex position
      simpa only [← Nat.add_assoc, atEnd] using ih (index - start + 1)

/-- A finite execution prefix is also a prefix of its participant's entire
executed path, with exactly the path from the cut as its continuation. -/
theorem endpointPath_prepend_traceBefore (run : Exec) (role : Fin n) (time : Nat) :
    endpointPath run role 0 =
      Path.prepend (endpointTrace role (run.traceBefore time)) (endpointPath run role time) := by
  induction time with
  | zero => rfl
  | succ index ih =>
    rw [Cfsm.Execution.traceBefore_succ, endpointTrace_append, Path.prepend_append, ← endpointPath_prepend_event]
    exact ih

/-- A finite rescheduling preserves each entire executed path, including
the action order before the common suffix. -/
theorem Reschedules.endpointPath_eq {first second : Exec} (same : Reschedules first second) (role : Fin n) :
    endpointPath first role 0 = endpointPath second role 0 := by
  obtain ⟨time, projected, common⟩ := same
  rw [endpointPath_prepend_traceBefore first role time, endpointPath_prepend_traceBefore second role time,
    projected role, ← Nat.add_zero time, ← endpointPath_suffix first role time 0,
    ← endpointPath_suffix second role time 0, common]

/-- Any finite prefix of a refined execution path has a feasible replay
in the replacement. The remaining reference events have a feasible
queue run, the original peers retain their local continuations, and the
SISO refinement relates the residual paths at the cut. -/
theorem exists_replay_cut_of_refined_execution {run : Exec} {hole : Fin n}
    {performed : List Act} {leftTail : Path Act} {replacement : Types} {candidateNext : Endpoint n Label SortName}
    (queues : replacement.queues = (run.states 0).queues)
    (peers : ∀ role, role ≠ hole → (run.states 0).endpoints role = replacement.endpoints role)
    (candidateRun : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
      performed (replacement.endpoints hole) candidateNext)
    (related : Refines (Path.prepend performed leftTail) (endpointPath run hole 0)) :
    ∃ (time : Nat) (first remaining : List Fifo) (cut : Types),
      Run Configuration.step first replacement cut ∧ cut.endpoints hole = candidateNext ∧
      endpointTrace hole first = performed ∧
      Refines leftTail (Path.prepend (endpointTrace hole remaining) (endpointPath run hole time)) ∧
      Run Cfsm.QueueStep remaining cut.queues (run.states time).queues ∧
      (∀ role, role ≠ hole → endpointTrace role (first ++ remaining) = endpointTrace role (run.traceBefore time)) ∧
      ∀ role, role ≠ hole → Run
        (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
        (endpointTrace role remaining) (cut.endpoints role) ((run.states time).endpoints role) := by
  obtain ⟨tested, pending, rightTail, inspected, matched, relatedTail⟩ := related.exists_prefix_match
  obtain ⟨time, _, through, atTime⟩ := endpointPath_prefix_cut inspected
  have view : endpointTrace hole (run.traceBefore time) = tested := through
  have reference := run.traceBefore_runs time
  obtain ⟨first, remaining, buffers, early, late, ownOrder, pendingOrder, otherOrder⟩ :=
    exists_fifo_queue_cut_of_matches hole (Configuration.queue_run reference) view matched
  obtain ⟨cut, reached, atCut, atBuffers, peerRuns⟩ :=
    Configuration.realize_replay_cut reference (queues.symm ▸ early) peers otherOrder (ownOrder.symm ▸ candidateRun)
  refine ⟨time, first, remaining, cut, reached, atCut, ownOrder, ?_, atBuffers.symm ▸ late, otherOrder, peerRuns⟩
  simpa only [pendingOrder, atTime] using relatedTail

end Mpst.Scoped.Async
