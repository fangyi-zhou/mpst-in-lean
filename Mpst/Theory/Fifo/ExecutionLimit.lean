import Mpst.Theory.Fifo.ExecutionPrefix

namespace Mpst.Cfsm.Execution

variable {n : Nat} {Message State : Type} {step : Event n Message → State → State → Prop}

private theorem event_eq_of_succ_trace_eq {first second : Execution step} {time : Nat}
    (prefixEq : first.traceBefore time = second.traceBefore time)
    (nextEq : first.traceBefore (time + 1) = second.traceBefore (time + 1)) :
    first.events time = second.events time := by
  rw [traceBefore_succ, traceBefore_succ, prefixEq] at nextEq
  have slots := List.append_cancel_left nextEq
  cases atFirst : first.events time <;> cases atSecond : second.events time <;> simp_all

/-- Coherent, growing prefixes of deterministic executions define one
execution that agrees with every prefix, including its states. -/
theorem exists_of_growing_prefixes {initial : State} {valid : State → Prop}
    (runs : Nat → Execution step) (cut : Nat → Nat)
    (starts : ∀ i, (runs i).states 0 = initial)
    (filled : ∀ i, ((runs i).traceBefore (cut i)).length = cut i)
    (grows : ∀ i, cut i < cut (i + 1))
    (keeps : ∀ i, (runs i).traceBefore (cut i) <+: (runs (i + 1)).traceBefore (cut (i + 1)))
    (validRuns : ∀ i time, valid ((runs i).states time))
    (deterministic : ∀ {event before first second}, valid before →
      step event before first → step event before second → first = second) :
    ∃ assembled : Execution step, assembled.states 0 = initial ∧
      (∀ time, ∃ event, assembled.events time = some event) ∧
      ∀ i, assembled.traceBefore (cut i) = (runs i).traceBefore (cut i) ∧
        ∀ time ≤ cut i, assembled.states time = (runs i).states time := by
  have cutEnough (i : Nat) : i ≤ cut i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (grows i))
  have cutMono {i j : Nat} (order : i ≤ j) : cut i ≤ cut j := by
    induction order with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grows j))
  have traceMono {i j : Nat} (order : i ≤ j) :
      (runs i).traceBefore (cut i) <+: (runs j).traceBefore (cut j) := by
    induction order with
    | refl => exact List.prefix_rfl
    | @step j _ ih => exact ih.trans (keeps j)
  have traceAgrees {i j time : Nat} (order : i ≤ j) (within : time ≤ cut i) :
      (runs i).traceBefore time = (runs j).traceBefore time := by
    rw [← (runs i).traceBefore_take within (filled i),
      ← (runs j).traceBefore_take (Nat.le_trans within (cutMono order)) (filled j)]
    obtain ⟨suffix, shape⟩ := traceMono order
    rw [← shape, List.take_append_of_le_length (by simpa only [filled i] using within)]
  have eventAgrees {i j time : Nat} (order : i ≤ j) (within : time < cut i) :
      (runs i).events time = (runs j).events time :=
    event_eq_of_succ_trace_eq (traceAgrees order (Nat.le_of_lt within)) (traceAgrees order within)
  have stateAgrees {i j time : Nat} (order : i ≤ j) (within : time ≤ cut i) :
      (runs i).states time = (runs j).states time := by
    induction time with
    | zero => exact (starts i).trans (starts j).symm
    | succ time ih =>
      have before := ih (Nat.le_of_succ_le within)
      have events := eventAgrees order within
      cases fires : (runs i).events time with
      | none =>
        have noEvent := events.symm.trans fires
        have first := (runs i).follows time
        have last := (runs j).follows time
        simp only [ExecutionStep, fires] at first
        simp only [ExecutionStep, noEvent] at last
        exact first.1.trans (before.trans last.1.symm)
      | some event =>
        have first := event_step fires
        have last := event_step (events.symm.trans fires)
        exact deterministic (validRuns i time) first (before.symm ▸ last)
  let assembled : Execution step :=
    ⟨fun time => (runs time).states time, fun time => (runs (time + 1)).events time, fun time => by
      have atTime := stateAgrees (Nat.le_succ time) (cutEnough time)
      have legal := (runs (time + 1)).follows time
      rw [atTime]
      exact legal⟩
  have exactEvents {i time : Nat} (within : time < cut i) :
      assembled.events time = (runs i).events time := by
    change (runs (time + 1)).events time = _
    rcases Nat.le_total (time + 1) i with earlier | later
    · exact eventAgrees earlier (cutEnough (time + 1))
    · exact (eventAgrees later within).symm
  refine ⟨assembled, starts 0, ?_, ?_⟩
  · intro time
    have format := (runs (time + 1)).traceBefore_take (cutEnough (time + 1)) (filled (time + 1))
    have full : ((runs (time + 1)).traceBefore (time + 1)).length = time + 1 := by
      rw [← format, List.length_take, filled]
      exact Nat.min_eq_left (cutEnough (time + 1))
    cases fires : assembled.events time with
    | none =>
      change (runs (time + 1)).events time = none at fires
      rw [traceBefore_succ, fires, Option.toList_none, List.append_nil] at full
      have bound := (runs (time + 1)).traceBefore_length_le time
      rw [full] at bound
      exact (Nat.not_succ_le_self time bound).elim
    | some event => exact ⟨event, rfl⟩
  · intro i
    have sameTrace {time : Nat} (bound : time ≤ cut i) :
        assembled.traceBefore time = (runs i).traceBefore time := by
      induction time with
      | zero => rfl
      | succ time ih =>
        rw [traceBefore_succ, traceBefore_succ, ih (Nat.le_of_succ_le bound), exactEvents bound]
    refine ⟨sameTrace (Nat.le_refl _), fun time within => ?_⟩
    change (runs time).states time = (runs i).states time
    rcases Nat.le_total time i with earlier | later
    · exact stateAgrees earlier (cutEnough time)
    · exact (stateAgrees later within).symm

end Mpst.Cfsm.Execution
