import Mpst.Scoped.Async.Execution.FiniteReplay

namespace Mpst.Scoped.Async

open Local.Async (Action Path Refines)

variable {n : Nat} {Label SortName State Control : Type}
variable {step : FifoEvent n Label SortName → State → State → Prop}
variable {transition : EndpointTransition n Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "LocalMove" => EndpointTransition.onAction transition
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

theorem endpointTrace_before_selected {run : Cfsm.Execution step} {role : Fin n} {start index : Nat} {event : Fifo}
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
theorem endpointPath_prefix_cut {run : Cfsm.Execution step} {role : Fin n} {start : Nat}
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
      have path : endpointPath run role start =
          Path.cons (endpointAction event) (endpointPath run role (index + 1)) :=
        Cfsm.Execution.projectedPath_cons_selected selection
      have head := congrArg (·.atIndex 0) path
      have suffix : (endpointPath run role start).tail = endpointPath run role (index + 1) := by
        simpa only [Path.cons_tail] using congrArg Path.tail path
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

theorem endpointPath_head_of_fired {run : Cfsm.Execution step} {role : Fin n} {index : Nat} {event : Fifo}
    (fired : run.events index = some event) (active : event.subject = role) :
    (endpointPath run role index).atIndex 0 = some (endpointAction event) :=
  Cfsm.Execution.projectedPath_head_of_fired fired active

/-- Restricting the global execution to a suffix also restricts each
participant's executed path to that suffix. -/
theorem endpointPath_suffix (run : Cfsm.Execution step) (role : Fin n) (start time : Nat) :
    endpointPath (run.suffix start) role time = endpointPath run role (start + time) :=
  Cfsm.Execution.projectedPath_suffix run (fun event => event.subject = role) endpointAction start time

/-- A finite execution prefix is also a prefix of its participant's entire
executed path, with exactly the path from the cut as its continuation. -/
theorem endpointPath_prepend_traceBefore (run : Cfsm.Execution step) (role : Fin n) (time : Nat) :
    endpointPath run role 0 =
      Path.prepend (endpointTrace role (run.traceBefore time)) (endpointPath run role time) := by
  simpa only [endpointPath, endpointTrace, Cfsm.Execution.projectedTrace_eq_filterMap] using
    Cfsm.Execution.projectedPath_prepend_traceBefore run (fun event => event.subject = role) endpointAction time

/-- A finite rescheduling preserves each entire executed path, including
the action order before the common suffix. -/
theorem Reschedules.endpointPath_eq {first second : Cfsm.Execution step} (same : Reschedules first second) (role : Fin n) :
    endpointPath first role 0 = endpointPath second role 0 := by
  obtain ⟨time, projected, common⟩ := same
  rw [endpointPath_prepend_traceBefore first role time, endpointPath_prepend_traceBefore second role time,
    projected role, ← Nat.add_zero time, ← endpointPath_suffix first role time 0,
    ← endpointPath_suffix second role time 0, common]

/-- Any finite prefix of a refined execution path has a feasible replay
in the replacement. The remaining reference events have a feasible
queue run, the original peers retain their local continuations, and the
SISO refinement relates the residual paths at the cut. -/
theorem exists_replay_cut_of_refined_execution_with {run : ProductExec} {hole : Fin n}
    {performed : List Act} {leftTail : Path Act} {replacement : Product} {candidateNext : Control}
    (queues : replacement.queues = (run.states 0).queues)
    (peers : ∀ role, role ≠ hole → (run.states 0).endpoints role = replacement.endpoints role)
    (candidateRun : Run LocalMove
      performed (replacement.endpoints hole) candidateNext)
    (related : Refines (Path.prepend performed leftTail) (endpointPath run hole 0)) :
    ∃ (time : Nat) (first remaining : List Fifo) (cut : Product),
      Run ProductStep first replacement cut ∧ cut.endpoints hole = candidateNext ∧
      endpointTrace hole first = performed ∧
      Refines leftTail (Path.prepend (endpointTrace hole remaining) (endpointPath run hole time)) ∧
      Run Cfsm.QueueStep remaining cut.queues (run.states time).queues ∧
      (∀ role, role ≠ hole → endpointTrace role (first ++ remaining) = endpointTrace role (run.traceBefore time)) ∧
      ∀ role, role ≠ hole → Run
        LocalMove
        (endpointTrace role remaining) (cut.endpoints role) ((run.states time).endpoints role) := by
  obtain ⟨tested, pending, rightTail, inspected, matched, relatedTail⟩ := related.exists_prefix_match
  obtain ⟨time, _, through, atTime⟩ := endpointPath_prefix_cut inspected
  have view : endpointTrace hole (run.traceBefore time) = tested := through
  have reference := run.traceBefore_runs time
  obtain ⟨first, remaining, buffers, early, late, ownOrder, pendingOrder, otherOrder⟩ :=
    exists_fifo_queue_cut_of_matches hole (Configuration.queue_run_with reference) view matched
  obtain ⟨cut, reached, atCut, atBuffers, peerRuns⟩ :=
    Configuration.realize_replay_cut_with reference (queues.symm ▸ early) peers otherOrder (ownOrder.symm ▸ candidateRun)
  refine ⟨time, first, remaining, cut, reached, atCut, ownOrder, ?_, atBuffers.symm ▸ late, otherOrder, peerRuns⟩
  simpa only [pendingOrder, atTime] using relatedTail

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
        (endpointTrace role remaining) (cut.endpoints role) ((run.states time).endpoints role) :=
  exists_replay_cut_of_refined_execution_with queues peers candidateRun related

end Mpst.Scoped.Async
