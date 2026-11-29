import Mpst.Scoped.AsyncFairReplay

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Cfg" => Configuration n Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private abbrev Ended (state : Cfg) : Prop := ∀ role, Local.observes (state.endpoints role) .end

/-- A round invariant has a terminating case and a rescheduling that
performs one whole round with an action by every participant. -/
def NormalizesRounds (invariant : Cfg → Prop) : Prop :=
  ∀ run : Exec, invariant (run.states 0) → run.Fair →
    Ended (run.states 0) ∨
      ∃ (ordered : Exec) (trace : List Fifo),
        ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Reschedules ordered run ∧
        ordered.traceBefore trace.length = trace ∧ invariant (ordered.states trace.length) ∧
        ∀ role, ∃ event ∈ trace, event.subject = role

private theorem endpointTrace_nonempty_of_member {trace : List Fifo} {event : Fifo} {role : Fin n}
    (present : event ∈ trace) (subject : event.subject = role) :
    0 < (endpointTrace role trace).length := by
  apply List.length_pos_of_mem (a := endpointAction event)
  apply List.mem_filterMap.mpr
  exact ⟨event, present, by simp [subject]⟩

private theorem many_rounds {invariant : Cfg → Prop} (rounds : NormalizesRounds invariant) (count : Nat)
    {run : Exec} (fair : run.Fair) (active : invariant (run.states 0)) :
    ∃ (ordered : Exec) (time : Nat), ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Reschedules ordered run ∧
      invariant (ordered.states time) ∧
      (Ended (ordered.states time) ∨ ∀ role, count ≤ (endpointTrace role (ordered.traceBefore time)).length) := by
  induction count generalizing run with
  | zero => exact ⟨run, 0, rfl, fair, Reschedules.refl run, active, .inr (fun _ => Nat.zero_le _)⟩
  | succ count ih =>
    rcases rounds run active fair with done | ⟨first, trace, starts, firstFair, schedule, atFirst, ready, everyRole⟩
    · exact ⟨run, 0, rfl, fair, Reschedules.refl run, active, .inl done⟩
    · let tail := first.suffix trace.length
      obtain ⟨last, time, resumed, restFair, moves, stable, choice⟩ :=
        ih (run := tail) (firstFair.suffix _) ready
      obtain ⟨ordered, initial, orderedFair, firstTrace, aligns, preserves⟩ :=
        reschedule_suffix moves resumed restFair (by rw [atFirst])
      have reaches := congrArg (fun execution : Exec => execution.states time) aligns
      change ordered.states (trace.length + time) = last.states time at reaches
      refine ⟨ordered, trace.length + time, initial.trans starts, orderedFair, preserves.trans schedule,
        reaches.symm ▸ stable, ?_⟩
      rcases choice with terminal | many
      · exact .inl (reaches.symm ▸ terminal)
      · right
        intro role
        rw [Cfsm.Execution.traceBefore_add ordered trace.length time, firstTrace, aligns, atFirst,
          endpointTrace_append, List.length_append]
        obtain ⟨action, member, owner⟩ := everyRole role
        have positive := endpointTrace_nonempty_of_member member owner
        have bound := many role
        omega

private theorem endpointTrace_length_le (run : Exec) (role : Fin n) (time : Nat) :
    (endpointTrace role (run.traceBefore time)).length ≤ time :=
  Nat.le_trans (List.length_filterMap_le _ _) (run.traceBefore_length_le time)

private theorem no_step_of_ended {state target : Cfg} {event : Fifo} (ended : Ended state)
    (step : Configuration.step event state target) : False := by
  obtain ⟨head, shown, move⟩ := Local.observes_step_iff.mpr step.1
  have endHead := Local.observes_functional shown (ended event.subject)
  cases endHead
  cases move

private theorem Reschedules.terminal_later {ordered run : Exec}
    (schedule : Reschedules ordered run) {time : Nat} (ended : Ended (ordered.states time)) (i : Nat) :
    ∃ j, i ≤ j ∧ run.states j = ordered.states time := by
  have none : ordered.events time = none := by
    cases chosen : ordered.events time with
    | none => rfl
    | some event => exact (no_step_of_ended ended (Cfsm.Execution.event_step chosen)).elim
  obtain ⟨cut, same, suffix⟩ := schedule
  let j := max i (max time cut)
  have later : time ≤ j := by omega
  have cutFirst : cut ≤ j := by omega
  obtain ⟨_, together⟩ := Reschedules.after same suffix cutFirst
  have state := congrArg (fun path : Exec => path.states 0) together
  have final : ordered.states j = ordered.states time := (Cfsm.Execution.stopped_after none j later).2
  exact ⟨j, Nat.le_max_left _ _, state.symm.trans final⟩

private theorem prefix_of_common {A : Type} {first last common : List A}
    (one : first <+: common) (two : last <+: common) (size : first.length ≤ last.length) :
    first <+: last := by
  rw [List.prefix_iff_eq_take] at one two ⊢
  rw [two, List.take_take, Nat.min_eq_left size]
  exact one

private theorem endpointTrace_prefix (run : Exec) (role : Fin n) {fromTime toTime : Nat}
    (prior : fromTime ≤ toTime) : endpointTrace role (run.traceBefore fromTime) <+: endpointTrace role (run.traceBefore toTime) :=
  (run.traceBefore_prefix prior).filterMap _

private theorem Reschedules.role_prefix {first last : Exec} (schedule : Reschedules first last)
    (role : Fin n) {i j : Nat}
    (length : (endpointTrace role (first.traceBefore i)).length ≤
      (endpointTrace role (last.traceBefore j)).length) :
    endpointTrace role (first.traceBefore i) <+: endpointTrace role (last.traceBefore j) := by
  obtain ⟨cut, exactTrace, suffix⟩ := schedule
  let longer := max cut (max i j)
  have traceEq := (Reschedules.after exactTrace suffix (i := longer) (by omega)).1 role
  refine prefix_of_common (endpointTrace_prefix first role (toTime := longer) (by omega)) ?_ length
  rw [traceEq]
  exact endpointTrace_prefix last role (by omega)

theorem Reschedules.symm {first last : Exec} (reschedule : Reschedules first last) : Reschedules last first := by
  obtain ⟨cut, roles, tail⟩ := reschedule
  exact ⟨cut, fun role => (roles role).symm, tail.symm⟩

private theorem channelMessages_prefix {first last : List Fifo} {direction : Direction} {channel : Cfsm.Channel n}
    (included : first <+: last) : Cfsm.channelMessages direction channel first <+: Cfsm.channelMessages direction channel last :=
  included.filterMap _

private theorem sends_prefix_of_role_prefix {first last : List Fifo} (channel : Cfsm.Channel n)
    (localPrefix : endpointTrace channel.sender first <+: endpointTrace channel.sender last) :
    Cfsm.channelMessages .send channel first <+: Cfsm.channelMessages .send channel last := by
  rw [← endpointMessages_endpointTrace .send channel first, ← endpointMessages_endpointTrace .send channel last]
  exact localPrefix.filterMap _

private theorem receives_eq_of_role_eq {first last : List Fifo} (channel : Cfsm.Channel n)
    (localEq : endpointTrace channel.receiver first = endpointTrace channel.receiver last) :
    Cfsm.channelMessages .receive channel first = Cfsm.channelMessages .receive channel last := by
  rw [← endpointMessages_endpointTrace .receive channel first, ← endpointMessages_endpointTrace .receive channel last]
  exact congrArg (endpointMessages .receive channel.sender) localEq

private theorem event_of_filtered_growth {A : Type} (run : Exec) (keep : Fifo → Option A) {start stop : Nat}
    (later : start ≤ stop)
    (grows : ((run.traceBefore start).filterMap keep).length < ((run.traceBefore stop).filterMap keep).length) :
    ∃ i, start ≤ i ∧ ∃ event result, run.events i = some event ∧ keep event = some result := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le later
  rw [Cfsm.Execution.traceBefore_add, List.filterMap_append, List.length_append] at grows
  let fresh := ((run.suffix start).traceBefore gap).filterMap keep
  cases newEvents : fresh with
  | nil =>
    change ((run.traceBefore start).filterMap keep).length <
      ((run.traceBefore start).filterMap keep).length + fresh.length at grows
    rw [newEvents] at grows
    simp at grows
  | cons first rest =>
    have newEvent : first ∈ ((run.suffix start).traceBefore gap).filterMap keep := by
      change first ∈ fresh
      rw [newEvents]
      exact List.mem_cons_self
    obtain ⟨event, present, kind⟩ := List.mem_filterMap.mp newEvent
    obtain ⟨index, _, emitted⟩ := Cfsm.Execution.mem_traceBefore_iff.mp present
    exact ⟨start + index, Nat.le_add_right _ _, event, first, emitted, kind⟩

private theorem receives_from_checkpoint {run ordered : Exec} (schedule : Reschedules ordered run)
    {start time : Nat} {channel : Cfsm.Channel n} {message : Label × List SortName}
    {rest : List (Label × List SortName)}
    (initial : ordered.states 0 = run.states 0)
    (empty : (ordered.states time).queues channel = [])
    (senderLength : (endpointTrace channel.sender (run.traceBefore start)).length ≤
      (endpointTrace channel.sender (ordered.traceBefore time)).length)
    (pending : (run.states start).queues channel = message :: rest) :
    ∃ j, start ≤ j ∧ run.events j = some ⟨.receive, channel, message⟩ := by
  have sent := sends_prefix_of_role_prefix channel (schedule.symm.role_prefix channel.sender senderLength)
  have before := Configuration.queue_balance (run.traceBefore_runs start) channel
  have after := Configuration.queue_balance (ordered.traceBefore_runs time) channel
  rw [initial, empty, List.append_nil] at after
  rw [pending] at before
  have beforeCount := congrArg List.length before
  have afterCount := congrArg List.length after
  simp only [List.length_append, List.length_cons] at beforeCount afterCount
  have sendCount := sent.length_le
  have more : (Cfsm.channelMessages .receive channel (run.traceBefore start)).length <
      (Cfsm.channelMessages .receive channel (ordered.traceBefore time)).length := by omega
  obtain ⟨cut, prefixes, tail⟩ := schedule
  let final := max cut (max start time)
  have later := channelMessages_prefix (direction := .receive) (channel := channel)
    (ordered.traceBefore_prefix (first := time) (last := final) (by omega))
  have agrees := receives_eq_of_role_eq channel
    ((Reschedules.after prefixes tail (i := final) (by omega)).1 channel.receiver)
  have receivesMore : (Cfsm.channelMessages .receive channel (run.traceBefore start)).length <
      (Cfsm.channelMessages .receive channel (run.traceBefore final)).length :=
    Nat.lt_of_lt_of_le more (agrees ▸ later.length_le)
  obtain ⟨j, afterStart, moved, witness, emitted, kind⟩ :=
    event_of_filtered_growth run
      (fun event => if event.direction = .receive ∧ event.channel = channel then some event.message else none)
      (start := start) (stop := final) (by omega) receivesMore
  have has : moved.direction = .receive ∧ moved.channel = channel := by
    split at kind
    · assumption
    · cases kind
  obtain ⟨direction, actualChannel, payload⟩ := moved
  obtain ⟨side, same⟩ := has
  change direction = .receive at side
  change actualChannel = channel at same
  subst direction actualChannel
  obtain ⟨index, future, _, exactHead⟩ :=
    run.first_receive_head Configuration.queues (fun step => step.2.2) pending afterStart emitted
  exact ⟨index, future, exactHead⟩

private theorem role_event_from_checkpoint {run ordered : Exec} (schedule : Reschedules ordered run)
    {start time : Nat} (role : Fin n)
    (growth : (endpointTrace role (run.traceBefore start)).length <
      (endpointTrace role (ordered.traceBefore time)).length) :
    ∃ j, start ≤ j ∧ ∃ event, run.events j = some event ∧ event.subject = role := by
  obtain ⟨cut, prefixes, tail⟩ := schedule
  let final := max cut (max start time)
  have later := (endpointTrace_prefix ordered role (fromTime := time) (toTime := final) (by omega)).length_le
  have agrees := (Reschedules.after prefixes tail (i := final) (by omega)).1 role
  have increases := Nat.lt_of_lt_of_le growth (agrees ▸ later)
  obtain ⟨j, timeBound, action, result, fired, kind⟩ :=
    event_of_filtered_growth run (fun event => if event.subject = role then some (endpointAction event) else none)
      (start := start) (stop := final) (by omega) increases
  have actor : action.subject = role := by
    split at kind
    · assumption
    · cases kind
  exact ⟨j, timeBound, action, fired, actor⟩

private theorem waiting_receives_if_role_moves {run : Exec} {channel : Cfsm.Channel n} {start : Nat}
    (input : Local.Ready ((run.states start).endpoints channel.receiver) .receive channel.sender)
    (occurs : ∃ j, start ≤ j ∧ ∃ event, run.events j = some event ∧ event.subject = channel.receiver) :
    ∃ j, start ≤ j ∧ ∃ message, run.events j = some ⟨.receive, channel, message⟩ := by
  let test := fun (event : Fifo) => event.subject = channel.receiver
  cases picked : run.nextSelected test start with
  | none =>
    obtain ⟨j, later, actual, dispatched, fromRole⟩ := occurs
    exact ((Cfsm.Execution.nextSelected_none_iff run test start).mp picked j later actual dispatched fromRole).elim
  | some next =>
    obtain ⟨index, event⟩ := next
    obtain ⟨later, fired, role, _⟩ := Cfsm.Execution.nextSelected_spec picked
    obtain ⟨_, move, _⟩ := endpointPath_step (role := channel.receiver) picked
    obtain ⟨label, sorts, after, waits⟩ := input
    have localMove : Local.Step event.direction (peer event) event.message.1 event.message.2
        ((run.states start).endpoints channel.receiver) ((run.states (index + 1)).endpoints channel.receiver) := move
    obtain ⟨direction, other⟩ := localMove.direction_peer waits
    let reference : Fifo := ⟨.receive, channel, (label, sorts)⟩
    have same : event.channel = channel :=
      congrArg Prod.snd (Cfsm.Event.key_of_subject_peer (second := reference) direction role other)
    obtain ⟨actualDir, actualChannel, payload⟩ := event
    change actualDir = .receive at direction
    change actualChannel = channel at same
    subst actualDir actualChannel
    exact ⟨index, later, payload, fired⟩

private theorem role_event_of_terminal {run : Exec} {start : Nat} {channel : Cfsm.Channel n}
    (input : Local.Ready ((run.states start).endpoints channel.receiver) .receive channel.sender)
    (eventuallyEnds : ∃ j, start ≤ j ∧ Ended (run.states j)) :
    ∃ j, start ≤ j ∧ ∃ event, run.events j = some event ∧ event.subject = channel.receiver := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨endTime, later, ends⟩ := eventuallyEnds
  have idle := endpoint_idle (run := run) (role := channel.receiver) later
    (fun j delayed _ event fired actor => absent ⟨j, delayed, event, fired, actor⟩)
  obtain ⟨label, sorts, after, step⟩ := input
  obtain ⟨_, visible, move⟩ := Local.observes_step_iff.mpr step
  have endView := Local.observes_functional visible (idle ▸ ends channel.receiver)
  cases endView
  cases move

/-- If characteristic rounds return to empty queues and engage every
participant, all fair executions discharge queued messages and pending inputs. -/
theorem live_of_normalizes_rounds {invariant : Cfg → Prop} (rounds : NormalizesRounds invariant)
    (empty : ∀ state, invariant state → state.queues = Cfsm.emptyQueues) {state : Cfg} (initial : invariant state) :
    Cfsm.Live Configuration.step Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) state := by
  intro run begins fair
  have checkpoint (i : Nat) := many_rounds rounds (i + 1) fair (begins.symm ▸ initial)
  constructor
  · intro i channel message rest pending
    obtain ⟨ordered, time, sameStart, _, schedule, stable, outcome⟩ := checkpoint i
    rcases outcome with ended | performed
    · obtain ⟨terminal, later, exactEnd⟩ := schedule.terminal_later ended i
      have atTerminal : (run.states terminal).queues channel = [] := by
        rw [exactEnd, empty _ stable]
        rfl
      exact receives_from_checkpoint (Reschedules.refl run) rfl atTerminal
        (endpointTrace_prefix run channel.sender later).length_le pending
    · have count := performed channel.sender
      have before := endpointTrace_length_le run channel.sender i
      have cleared : (ordered.states time).queues channel = [] := by rw [empty _ stable]; rfl
      exact receives_from_checkpoint schedule sameStart cleared (by omega) pending
  · intro i channel input
    obtain ⟨ordered, time, _, _, schedule, _, outcome⟩ := checkpoint i
    apply waiting_receives_if_role_moves input
    rcases outcome with ended | performed
    · obtain ⟨terminal, later, final⟩ := schedule.terminal_later ended i
      exact role_event_of_terminal input ⟨terminal, later, final.symm ▸ ended⟩
    · have before := endpointTrace_length_le run channel.receiver i
      have after := performed channel.receiver
      exact role_event_from_checkpoint schedule (time := time) channel.receiver (by omega)

end Mpst.Scoped.Async
