import Mpst.Theory.Cfsm.Async

namespace Mpst.Cfsm

variable {n : Nat} {Message State : Type} {step : Event n Message → State → State → Prop}

def ExecutionStep (step : Event n Message → State → State → Prop)
    (event : Option (Event n Message)) (before after : State) : Prop :=
  match event with
  | some action => step action before after
  | none => after = before ∧ ∀ action next, ¬ step action before next

/-- An unbounded FIFO execution. Once it ends at a state without a step, the
state repeats with no event. This includes both finite maximal executions and
infinite executions in the same representation. -/
structure Execution (step : Event n Message → State → State → Prop) where
  states : Nat → State
  events : Nat → Option (Event n Message)
  follows : ∀ i, ExecutionStep step (events i) (states i) (states (i + 1))

theorem exists_first_index {holds : Nat → Prop} {start bound : Nat}
    (witness : ∃ j, start ≤ j ∧ j ≤ bound ∧ holds j) :
    ∃ j, start ≤ j ∧ j ≤ bound ∧ holds j ∧ ∀ k, start ≤ k → k < j → ¬ holds k := by
  classical
  induction bound with
  | zero =>
    obtain ⟨j, earlier, bound, yes⟩ := witness
    exact ⟨j, earlier, bound, yes, fun k _ before => by omega⟩
  | succ bound ih =>
    by_cases earlier : ∃ j, start ≤ j ∧ j ≤ bound ∧ holds j
    · obtain ⟨j, start, closed, yes, first⟩ := ih earlier
      exact ⟨j, start, Nat.le_succ_of_le closed, yes, first⟩
    · obtain ⟨j, fromStart, latest, yes⟩ := witness
      have last : j = bound + 1 := by
        by_cases le : j ≤ bound
        · exact (earlier ⟨j, fromStart, le, yes⟩).elim
        · omega
      exact ⟨j, fromStart, latest, yes, fun k fromStart earlierThan yes =>
        earlier ⟨k, fromStart, by omega, yes⟩⟩

namespace Execution

/-- The maximal execution of a state that has no outgoing transition. -/
def stopped (state : State) (stuck : ∀ event next, ¬ step event state next) : Execution step where
  states _ := state
  events _ := none
  follows _ := ⟨rfl, stuck⟩

def suffix (execution : Execution step) (start : Nat) : Execution step where
  states i := execution.states (start + i)
  events i := execution.events (start + i)
  follows i := execution.follows (start + i)

theorem runsTo (execution : Execution step) (i : Nat) :
    ∃ events, Run step events (execution.states 0) (execution.states i) := by
  induction i with
  | zero => exact ⟨[], .empty⟩
  | succ i ih =>
    obtain ⟨events, ran⟩ := ih
    have follows := execution.follows i
    cases emitted : execution.events i with
    | none =>
      simp only [ExecutionStep, emitted] at follows
      exact ⟨events, follows.1.symm ▸ ran⟩
    | some event =>
      simp only [ExecutionStep, emitted] at follows
      exact ⟨events ++ [event], ran.append (.cons follows .empty)⟩

/-- Selecting any branch discharges an enabled send. An enabled receive
must consume the queued message on the specified channel. -/
def _root_.Mpst.Cfsm.Event.Serves (later enabled : Event n Message) : Prop :=
  later.direction = enabled.direction ∧ later.channel = enabled.channel ∧
    (enabled.direction = .receive → later.message = enabled.message)

def Fair (execution : Execution step) : Prop :=
  ∀ i event next, step event (execution.states i) next →
    ∃ j, i ≤ j ∧ ∃ later, execution.events j = some later ∧
      later.Serves event

theorem Fair.suffix {execution : Execution step} (fair : execution.Fair) (start : Nat) :
    (execution.suffix start).Fair := by
  intro i event next ready
  obtain ⟨j, later, emitted, action, matching⟩ := fair (start + i) event next ready
  have starts : start ≤ j := by omega
  refine ⟨j - start, by omega, emitted, ?_, matching⟩
  simpa [Execution.suffix, Nat.add_sub_of_le starts] using action

theorem stopped_fair (state : State) (stuck : ∀ event next, ¬ step event state next) :
    (stopped state stuck).Fair := by
  intro i event next move
  exact (stuck event next move).elim

/-- The two progress obligations of a FIFO execution. A queued head must
eventually be consumed, as must every exposed input. -/
def Live (execution : Execution step) (queues : State → Queues n Message)
    (waiting : State → Channel n → Prop) : Prop :=
  (∀ i channel message rest, queues (execution.states i) channel = message :: rest →
    ∃ j, i ≤ j ∧ execution.events j = some ⟨.receive, channel, message⟩) ∧
  (∀ i channel, waiting (execution.states i) channel →
    ∃ j, i ≤ j ∧ ∃ message, execution.events j = some ⟨.receive, channel, message⟩)

/-- Add one transition before an execution beginning at its residual state. -/
def prepend {before : State} {event : Event n Message} (execution : Execution step)
    (move : step event before (execution.states 0)) : Execution step where
  states
    | 0 => before
    | i + 1 => execution.states i
  events
    | 0 => some event
    | i + 1 => execution.events i
  follows
    | 0 => move
    | i + 1 => execution.follows i

theorem Live.suffix {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    {execution : Execution step} (live : execution.Live queues waiting) (start : Nat) :
    (execution.suffix start).Live queues waiting := by
  constructor
  · intro i channel message rest queued
    obtain ⟨j, later, action⟩ := live.1 (start + i) channel message rest queued
    have starts : start ≤ j := by omega
    refine ⟨j - start, by omega, ?_⟩
    simpa [Execution.suffix, Nat.add_sub_of_le starts] using action
  · intro i channel waiting
    obtain ⟨j, later, message, action⟩ := live.2 (start + i) channel waiting
    have starts : start ≤ j := by omega
    refine ⟨j - start, by omega, message, ?_⟩
    simpa [Execution.suffix, Nat.add_sub_of_le starts] using action

end Execution

/-- A transition cannot disable a different enabled action. This property
depends on single-peer local menus and point-to-point FIFO queues. -/
def Persistent (step : Event n Message → State → State → Prop) : Prop :=
  ∀ ⦃before after ready : State⦄ ⦃performed pending : Event n Message⦄,
    step performed before after → step pending before ready →
    ¬ performed.Serves pending → ∃ next, step pending after next

theorem Execution.Fair.prepend (persistent : Persistent step) {execution : Execution step}
    (fair : execution.Fair) {before : State} {event : Event n Message}
    (move : step event before (execution.states 0)) : (execution.prepend move).Fair := by
  intro i pending ready enabled
  cases i with
  | zero =>
    by_cases served : event.Serves pending
    · exact ⟨0, Nat.le_refl _, event, rfl, served⟩
    · obtain ⟨next, stillEnabled⟩ := persistent move enabled served
      obtain ⟨j, _, later, emitted, matching⟩ := fair 0 pending next stillEnabled
      exact ⟨j + 1, Nat.zero_le _, later, emitted, matching⟩
  | succ i =>
    obtain ⟨j, later, action, emitted, matching⟩ := fair i pending ready enabled
    exact ⟨j + 1, Nat.succ_le_succ later, action, emitted, matching⟩


/-- Every fair schedule from the state must satisfy both FIFO liveness
obligations. -/
def Live (step : Event n Message → State → State → Prop)
    (queues : State → Queues n Message) (waiting : State → Channel n → Prop) (state : State) : Prop :=
  ∀ execution : Execution step, execution.states 0 = state →
    execution.Fair → execution.Live queues waiting

theorem Live.after_step {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    (persistent : Persistent step) {before after : State} {event : Event n Message}
    (live : Live step queues waiting before) (move : step event before after) :
    Live step queues waiting after := by
  intro execution starts fair
  have first : step event before (execution.states 0) := starts.symm ▸ move
  have prefixed := live (execution.prepend first) rfl (fair.prepend persistent first)
  have residual := prefixed.suffix 1
  have same : (execution.prepend first).suffix 1 = execution := by
    cases execution
    simp only [Execution.suffix, Execution.prepend, Nat.one_add]
  exact same ▸ residual

theorem Live.after_run {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    (persistent : Persistent step) {before after : State} {events : List (Event n Message)}
    (live : Live step queues waiting before) (run : Run step events before after) :
    Live step queues waiting after := by
  induction run with
  | empty => exact live
  | cons move _ ih => exact ih (live.after_step persistent move)

theorem Live.hasStep_of_waiting {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    {state : State} {channel : Channel n} (live : Live step queues waiting state)
    (pending : waiting state channel) : ∃ event next, step event state next := by
  classical
  apply Classical.byContradiction
  intro cannot
  have stuck : ∀ event next, ¬ step event state next :=
    fun event next move => cannot ⟨event, next, move⟩
  obtain ⟨_, _, message, sent⟩ :=
    (live _ rfl (Execution.stopped_fair state stuck)).2 0 channel pending
  cases sent

theorem Live.hasStep_of_queued {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    {state : State} {channel : Channel n} {message : Message} {rest : List Message}
    (live : Live step queues waiting state) (pending : queues state channel = message :: rest) :
    ∃ event next, step event state next := by
  classical
  apply Classical.byContradiction
  intro cannot
  have stuck : ∀ event next, ¬ step event state next :=
    fun event next move => cannot ⟨event, next, move⟩
  obtain ⟨_, _, sent⟩ :=
    (live _ rfl (Execution.stopped_fair state stuck)).1 0 channel message rest pending
  cases sent

end Mpst.Cfsm
