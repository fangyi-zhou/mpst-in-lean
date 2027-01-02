import Mpst.Theory.Fifo.Selection

namespace Mpst.Cfsm.Execution

variable {n : Nat} {M State : Type} {step : Event n M → State → State → Prop}

/-- The finite sequence of emitted events strictly before the given time. -/
def traceBefore (run : Execution step) (time : Nat) : List (Event n M) :=
  (List.range time).filterMap run.events

theorem traceBefore_succ (run : Execution step) (time : Nat) :
    run.traceBefore (time + 1) = run.traceBefore time ++ (run.events time).toList := by
  cases fired : run.events time <;> simp [traceBefore, List.range_succ, fired]

theorem suffix_add (run : Execution step) (start count : Nat) :
    run.suffix (start + count) = (run.suffix start).suffix count := by
  cases run
  simp [suffix, Nat.add_assoc]

theorem suffix_zero (run : Execution step) : run.suffix 0 = run := by
  cases run
  simp [suffix]

theorem traceBefore_add (run : Execution step) (start count : Nat) :
    run.traceBefore (start + count) =
      run.traceBefore start ++ (run.suffix start).traceBefore count := by
  induction count with
  | zero => simp [traceBefore]
  | succ count ih =>
    simp only [Nat.add_succ, traceBefore_succ, ih, suffix, List.append_assoc]

theorem mem_traceBefore_iff {run : Execution step} {time : Nat} {event : Event n M} :
    event ∈ run.traceBefore time ↔ ∃ i < time, run.events i = some event := by
  simp [traceBefore, List.mem_filterMap]

theorem traceBefore_prefix (run : Execution step) {first last : Nat} (ranges : first ≤ last) :
    run.traceBefore first <+: run.traceBefore last := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le ranges
  rw [traceBefore_add]
  exact List.prefix_append _ _

theorem traceBefore_length_le (run : Execution step) (time : Nat) :
    (run.traceBefore time).length ≤ time := by
  simpa [traceBefore] using List.length_filterMap_le run.events (List.range time)

/-- When all slots before the cut emit events, truncating its trace at
an earlier slot gives the trace up to that slot. -/
theorem traceBefore_take (run : Execution step) {time cut : Nat} (order : time ≤ cut)
    (filled : (run.traceBefore cut).length = cut) :
    (run.traceBefore cut).take time = run.traceBefore time := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le order
  have before := run.traceBefore_length_le time
  have after := (run.suffix time).traceBefore_length_le gap
  rw [traceBefore_add, List.length_append] at filled
  have size : (run.traceBefore time).length = time := by omega
  rw [traceBefore_add]
  exact (congrArg (fun count => List.take count _) size.symm).trans List.take_left

theorem traceBefore_runs (run : Execution step) (time : Nat) :
    Run step (run.traceBefore time) (run.states 0) (run.states time) := by
  induction time with
  | zero => exact .empty
  | succ time ih =>
    rw [traceBefore_succ]
    cases emitted : run.events time with
    | none =>
      have stopped := run.follows time
      simp only [ExecutionStep, emitted] at stopped
      have extended : Run step (run.traceBefore time) (run.states 0) (run.states (time + 1)) :=
        stopped.1.symm ▸ ih
      simpa using extended
    | some event =>
      exact ih.append (.cons (event_step emitted) .empty)

/-- The component of a state stays unchanged over a segment in which
none of the events affecting it are emitted. -/
theorem component_eq_of_idle {Component : Type} {run : Execution step} {start stop : Nat}
    (component : State → Component) (active : Event n M → Prop)
    (inactiveStep : ∀ {event before after}, step event before after → ¬ active event →
      component after = component before)
    (bounded : start ≤ stop)
    (inactive : ∀ index, start ≤ index → index < stop →
      ∀ event, run.events index = some event → ¬ active event) :
    component (run.states stop) = component (run.states start) := by
  have stays : ∀ offset, start + offset ≤ stop →
      component (run.states (start + offset)) = component (run.states start) := by
    intro offset
    induction offset with
    | zero => intro _; rfl
    | succ offset ih =>
      intro bound
      have earlier : start + offset < stop := by omega
      have still := ih (Nat.le_of_lt earlier)
      cases emitted : run.events (start + offset) with
      | none =>
        have follows := run.follows (start + offset)
        simp only [ExecutionStep, emitted] at follows
        exact follows.1 ▸ still
      | some event =>
        exact (inactiveStep (event_step emitted) (inactive _ (Nat.le_add_right _ _) earlier _ emitted)).trans still
  simpa only [Nat.add_sub_of_le bounded] using
    stays (stop - start) (by simpa only [Nat.add_sub_of_le bounded] using Nat.le_refl stop)

/-- After a stopped slot the execution stays stopped at that same state. -/
theorem stopped_after {run : Execution step} {start : Nat} (stopped : run.events start = none) (time : Nat)
    (later : start ≤ time) : run.events time = none ∧ run.states time = run.states start := by
  have steady : ∀ offset, run.events (start + offset) = none ∧
      run.states (start + offset) = run.states start := by
    intro offset
    induction offset with
    | zero => exact ⟨stopped, rfl⟩
    | succ offset ih =>
      have still := run.follows (start + offset)
      simp only [ExecutionStep, ih.1] at still
      have same : run.states (start + (offset + 1)) = run.states start := still.1.trans ih.2
      constructor
      · cases fired : run.events (start + (offset + 1)) with
        | none => rfl
        | some event =>
          have moved := event_step fired
          have stateEq : run.states (start + (offset + 1)) = run.states (start + offset) :=
            same.trans ih.2.symm
          rw [stateEq] at moved
          exact (still.2 _ _ moved).elim
      · exact same
  simpa only [Nat.add_sub_of_le later] using steady (time - start)

theorem traceBefore_length_of_fired {run : Execution step} {time : Nat} {event : Event n M}
    (fired : run.events time = some event) : (run.traceBefore time).length = time := by
  induction time generalizing event with
  | zero => rfl
  | succ time ih =>
    cases preceding : run.events time with
    | none =>
      have stopped := (stopped_after preceding (time + 1) (Nat.le_succ time)).1
      rw [fired] at stopped
      cases stopped
    | some earlier =>
      simp [traceBefore_succ, preceding, ih preceding]

/-- Prepending a finite run keeps any execution property preserved by
adding an initial step. The chosen suffix and prefix event sequence are exact. -/
theorem exists_prepend_run_with {keeps : Execution step → Prop}
    (preserves : ∀ {tail : Execution step} {event before} (move : step event before (tail.states 0)),
      keeps tail → keeps (tail.prepend move))
    {before after : State} {trace : List (Event n M)} (prefixRun : Run step trace before after)
    (rest : Execution step) (starts : rest.states 0 = after) (preserved : keeps rest) :
    ∃ run : Execution step, run.states 0 = before ∧ keeps run ∧
      run.traceBefore trace.length = trace ∧
      (∀ index, index < trace.length → run.events index = trace[index]?) ∧
      run.suffix trace.length = rest := by
  induction prefixRun with
  | empty =>
    refine ⟨rest, starts, preserved, rfl, (fun _ impossible => nomatch impossible), ?_⟩
    exact suffix_zero rest
  | @cons event start middle tail finish move _ ih =>
    obtain ⟨later, begins, fairLater, emitted, slots, suffixEq⟩ := ih starts
    have stepToStart : step event start (later.states 0) := begins.symm ▸ move
    refine ⟨later.prepend stepToStart, rfl, preserves stepToStart fairLater, ?_, ?_, ?_⟩
    · unfold traceBefore at emitted ⊢
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      change event :: (List.range tail.length).filterMap later.events = event :: tail
      rw [emitted]
    · intro index bound
      cases index with
      | zero => rfl
      | succ index => exact slots index (Nat.lt_of_succ_lt_succ bound)
    · have aligned : (later.prepend stepToStart).suffix (event :: tail).length = later.suffix tail.length := by
        cases later
        -- The first slot was prepended, so every later slot is offset by one.
        simp [Execution.prepend, Execution.suffix, Nat.succ_add]
      exact aligned.trans suffixEq

/-- A finite prefix ending at the start of a fair execution can be followed
by that execution while retaining fairness and recording its exact events. -/
theorem exists_prepend_run (persistent : Persistent step)
    {before after : State} {trace : List (Event n M)} (prefixRun : Run step trace before after)
    (rest : Execution step) (starts : rest.states 0 = after) (fair : rest.Fair) :
    ∃ run : Execution step, run.states 0 = before ∧ run.Fair ∧
      run.traceBefore trace.length = trace ∧
      (∀ index, index < trace.length → run.events index = trace[index]?) ∧
      run.suffix trace.length = rest :=
  exists_prepend_run_with (fun move later => later.prepend persistent move) prefixRun rest starts fair

end Mpst.Cfsm.Execution
