import Mpst.Scoped.Async.Diamond
import Mpst.Scoped.Async.Execution.Trace
import Mpst.Process.Async.Schedule
import Mpst.Theory.Fifo.LivenessTransfer

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName State Control : Type}
variable {step : FifoEvent n Label SortName → State → State → Prop}
variable {transition : EndpointTransition n Label SortName Control}

local notation "Types" => Configuration n Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "ProductMove" => EndpointTransition.onEvent transition
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

theorem endpointTrace_append (role : Fin n) (first second : List Fifo) :
    endpointTrace role (first ++ second) = endpointTrace role first ++ endpointTrace role second := by
  simp [endpointTrace]

private theorem endpointTrace_move_head {trace : List Fifo} {event : Fifo}
    (idle : ∀ action ∈ trace, event.subject ≠ action.subject) (role : Fin n) :
    endpointTrace role (event :: trace) = endpointTrace role (trace ++ [event]) := by
  rw [endpointTrace_append]
  by_cases active : event.subject = role
  · subst role
    have silent : endpointTrace event.subject trace = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro action present
      obtain ⟨other, belongs, selected⟩ := List.mem_filterMap.mp present
      have different := Ne.symm (idle other belongs)
      simp [different] at selected
    have head : endpointTrace event.subject (event :: trace) =
        endpointAction event :: endpointTrace event.subject trace := by
      simp [endpointTrace]
    rw [head, silent]
    simp [endpointTrace]
  · simp [endpointTrace, active]

/-- A finite rescheduling has the same per-role traces before a common
cut and the same execution afterward. -/
def Reschedules (first second : Cfsm.Execution step) : Prop :=
  ∃ cut, (∀ role, endpointTrace role (first.traceBefore cut) = endpointTrace role (second.traceBefore cut)) ∧
    first.suffix cut = second.suffix cut

theorem Reschedules.refl (run : Cfsm.Execution step) : Reschedules run run := ⟨0, fun _ => rfl, rfl⟩

theorem Reschedules.after {first second : Cfsm.Execution step} {cut : Nat}
    (same : ∀ role, endpointTrace role (first.traceBefore cut) = endpointTrace role (second.traceBefore cut))
    (suffix : first.suffix cut = second.suffix cut) {i : Nat} (later : cut ≤ i) :
    (∀ role, endpointTrace role (first.traceBefore i) = endpointTrace role (second.traceBefore i)) ∧
      first.suffix i = second.suffix i := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le later
  constructor
  · intro role
    simp only [Cfsm.Execution.traceBefore_add, endpointTrace_append, suffix, same role]
  · simp only [Cfsm.Execution.suffix_add, suffix]

theorem Reschedules.trans {first middle last : Cfsm.Execution step}
    (left : Reschedules first middle) (right : Reschedules middle last) : Reschedules first last := by
  obtain ⟨i, first, commonFirst⟩ := left
  obtain ⟨j, second, commonSecond⟩ := right
  obtain ⟨left, leftSuffix⟩ := Reschedules.after first commonFirst (Nat.le_max_left i j)
  obtain ⟨right, rightSuffix⟩ := Reschedules.after second commonSecond (Nat.le_max_right i j)
  exact ⟨max i j, fun role => (left role).trans (right role), leftSuffix.trans rightSuffix⟩

/-- Finite rescheduling preserves both liveness obligations. The
executions have a common suffix, and any earlier unresolved wait or
queued head still needs progress at that suffix. -/
theorem Reschedules.live_with {first second : ProductExec}
    (guard : transition.SingleGuard) (rescheduled : Reschedules first second)
    (live : second.Live Configuration.queues
      (Configuration.waitingWith transition)) :
    first.Live Configuration.queues
      (Configuration.waitingWith transition) := by
  obtain ⟨cut, _, tail⟩ := rescheduled
  apply Cfsm.Execution.Live.of_suffix (tail.symm ▸ live.suffix cut) (fun move => move.2.2)
  intro event before after channel move waiting
  by_cases active : event.subject = channel.receiver
  · obtain ⟨label, sorts, next, awaits⟩ := waiting
    have step := move.1
    change transition event.direction (peer event) event.message.1 event.message.2
      (before.endpoints event.subject) _ at step
    rw [active] at step
    obtain ⟨direction, otherPeer⟩ := guard step awaits
    let expected : Fifo := ⟨.receive, channel, (label, sorts)⟩
    have same : event.channel = channel :=
      congrArg Prod.snd (Cfsm.Event.key_of_subject_peer (second := expected) direction active otherPeer)
    exact .inl ⟨direction, same⟩
  · right
    simpa only [Configuration.waitingWith, move.2.1 channel.receiver (Ne.symm active)] using waiting

theorem Reschedules.live {first second : Exec} (rescheduled : Reschedules first second)
    (live : second.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    first.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) :=
  rescheduled.live_with (transition := Local.Step) (fun first second => Local.Step.direction_peer first second) live

/-- Rescheduling a suffix keeps the preceding finite trace unchanged. -/
theorem reschedule_suffix_with (persistent : Cfsm.Persistent step)
    {run rest : Cfsm.Execution step} {start : Nat}
    (follows : Reschedules rest (run.suffix start)) (starts : rest.states 0 = run.states start)
    (fair : rest.Fair) (length : (run.traceBefore start).length = start) :
    ∃ ordered : Cfsm.Execution step, ordered.states 0 = run.states 0 ∧ ordered.Fair ∧
      ordered.traceBefore start = run.traceBefore start ∧
      ordered.suffix start = rest ∧ Reschedules ordered run := by
  obtain ⟨ordered, initial, scheduled, upto, _, later⟩ :=
    Cfsm.Execution.exists_prepend_run persistent (run.traceBefore_runs start) rest starts fair
  rw [length] at upto later
  obtain ⟨time, traceEq, tail⟩ := follows
  refine ⟨ordered, initial, scheduled, upto, later, start + time, ?_, ?_⟩
  · intro role
    simp only [Cfsm.Execution.traceBefore_add ordered start time, Cfsm.Execution.traceBefore_add run start time,
      endpointTrace_append, upto, later, traceEq role]
  · rw [Cfsm.Execution.suffix_add ordered start time, Cfsm.Execution.suffix_add run start time, later, tail]

theorem reschedule_suffix {run rest : Exec} {start : Nat}
    (follows : Reschedules rest (run.suffix start)) (starts : rest.states 0 = run.states start)
    (fair : rest.Fair) (length : (run.traceBefore start).length = start) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧ ordered.Fair ∧
      ordered.traceBefore start = run.traceBefore start ∧
      ordered.suffix start = rest ∧ Reschedules ordered run :=
  reschedule_suffix_with Configuration.persistent follows starts fair length

/-- Promote the first action of one role to the start of a fair execution
when that action was already enabled. Fairness and each role's trace
are preserved, as is the suffix after the promoted action's old slot. -/
theorem fair_move_first_earlier_with (persistent : Cfsm.Persistent ProductStep) {run : ProductExec} {time : Nat} {event : Fifo} {after : Product}
    (fair : run.Fair) (fired : run.events time = some event)
    (idle : ∀ i < time, ∀ action, run.events i = some action → event.subject ≠ action.subject)
    (enabled : ProductStep event (run.states 0) after)
    (unique : ∀ {first second}, ProductMove event ((run.states 0).endpoints event.subject) first →
      ProductMove event ((run.states 0).endpoints event.subject) second → first = second) :
    ∃ ordered : ProductExec, ordered.states 0 = run.states 0 ∧ ordered.events 0 = some event ∧
      ordered.states 1 = after ∧ ordered.Fair ∧ Reschedules ordered run ∧
      ordered.suffix (time + 1) = run.suffix (time + 1) := by
  have otherRoles : ∀ action ∈ run.traceBefore time, event.subject ≠ action.subject := by
    intro action member
    obtain ⟨i, before, emitted⟩ := Cfsm.Execution.mem_traceBefore_iff.mp member
    exact idle i before action emitted
  have normalized := Configuration.move_first_earlier_with_unique (run.traceBefore_runs time)
    (Cfsm.Execution.event_step fired) ⟨after, enabled⟩ otherRoles unique
  have length : (event :: run.traceBefore time).length = time + 1 := by
    simp [Cfsm.Execution.traceBefore_length_of_fired fired]
  obtain ⟨ordered, starts, scheduled, trace, slots, tail⟩ :=
    Cfsm.Execution.exists_prepend_run persistent normalized
      (run.suffix (time + 1)) (by simp [Cfsm.Execution.suffix]) (fair.suffix _)
  rw [length] at trace tail
  have atZero : ordered.events 0 = some event := slots 0 (Nat.zero_lt_succ _)
  have firstStep : ProductStep event (run.states 0) (ordered.states 1) :=
    starts ▸ Cfsm.Execution.event_step atZero
  refine ⟨ordered, starts, atZero, Configuration.stepWith_unique_of unique firstStep enabled,
    scheduled, ⟨time + 1, ?_, tail⟩, tail⟩
  intro role
  rw [trace, Cfsm.Execution.traceBefore_succ, fired]
  exact endpointTrace_move_head otherRoles role

theorem fair_move_first_earlier {run : Exec} {time : Nat} {event : Fifo} {after : Types}
    (fair : run.Fair) (fired : run.events time = some event)
    (idle : ∀ i < time, ∀ action, run.events i = some action → event.subject ≠ action.subject)
    (enabled : Configuration.step event (run.states 0) after)
    (unique : ∀ {first second}, EndpointStep event ((run.states 0).endpoints event.subject) first →
      EndpointStep event ((run.states 0).endpoints event.subject) second → first = second) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧ ordered.events 0 = some event ∧
      ordered.states 1 = after ∧ ordered.Fair ∧ Reschedules ordered run ∧
      ordered.suffix (time + 1) = run.suffix (time + 1) :=
  fair_move_first_earlier_with Configuration.persistent fair fired idle enabled unique

private theorem first_actor_services_with (guard : transition.SingleGuard) {run : ProductExec} {requested fired : Fifo} {requestedAfter : Product}
    {time : Nat} (ready : ProductStep requested (run.states 0) requestedAfter)
    (selected : run.nextSelected (fun event => event.subject = requested.subject) 0 = some (time, fired)) :
    fired.Serves requested ∧ ∃ firstAfter, ProductStep fired (run.states 0) firstAfter := by
  obtain ⟨_, emitted, owner, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
  obtain ⟨_, localMove, _⟩ := endpointPath_step_with selected
  have expected : transition requested.direction (peer requested) requested.message.1 requested.message.2
      ((run.states 0).endpoints requested.subject) (requestedAfter.endpoints requested.subject) :=
    ready.1
  have performed : transition fired.direction (peer fired) fired.message.1 fired.message.2
      ((run.states 0).endpoints requested.subject) ((run.states (time + 1)).endpoints requested.subject) := localMove
  obtain ⟨direction, samePeer⟩ := guard performed expected
  have sameChannel : fired.channel = requested.channel :=
    congrArg Prod.snd (Cfsm.Event.key_of_subject_peer direction owner samePeer)
  have accepts : requested.direction = .receive →
      fired.message = requested.message := by
    intro receive
    have queued : (run.states 0).queues requested.channel =
        requested.message :: requestedAfter.queues requested.channel := by
      simpa only [receive] using ready.2.2.1
    have observed : run.events time = some ⟨.receive, requested.channel, fired.message⟩ := by
      obtain ⟨side, channel, message⟩ := fired
      change side = requested.direction at direction
      change channel = requested.channel at sameChannel
      rw [receive] at direction
      subst side channel
      exact emitted
    obtain ⟨when, _, noLater, matchesHead⟩ :=
      run.first_receive_head Configuration.queues (fun move => move.2.2)
        queued (Nat.zero_le time) observed
    have sameTime : when = time := by
      apply Nat.le_antisymm noLater
      apply Classical.byContradiction
      intro earlier
      have belongs : (⟨.receive, requested.channel, requested.message⟩ : Fifo).subject = requested.subject := by
        simp [Cfsm.Event.subject, receive]
      exact earliest when (Nat.zero_le _) (by omega) _ matchesHead belongs
    rw [sameTime] at matchesHead
    have same : fired = ⟨.receive, requested.channel, requested.message⟩ :=
      Option.some.inj (emitted.symm.trans matchesHead)
    have message := congrArg Cfsm.Event.message same
    exact message
  refine ⟨⟨direction, sameChannel, accepts⟩, ?_⟩
  apply Configuration.enabled_of_endpoint_step_with (next := (run.states (time + 1)).endpoints requested.subject)
  · rw [owner]
    exact localMove
  · intro onInput
    have expectedInput := direction.symm.trans onInput
    have head : (run.states 0).queues requested.channel =
        requested.message :: requestedAfter.queues requested.channel := by
      simpa only [expectedInput] using ready.2.2.1
    exact ⟨requestedAfter.queues requested.channel, by rwa [sameChannel, accepts expectedInput]⟩

/-- An enabled request is served at the start of some fair rescheduling.
For an output this may be a different offered label on the same channel.
A receive still consumes the original head. -/
theorem fair_start_with_product_service (guard : transition.SingleGuard) {run : ProductExec} {request : Fifo} {after : Product}
    (fair : run.Fair) (ready : ProductStep request (run.states 0) after)
    (unique : ∀ {event first second}, event.subject = request.subject →
      ProductMove event ((run.states 0).endpoints event.subject) first →
      ProductMove event ((run.states 0).endpoints event.subject) second → first = second) :
    ∃ ordered : ProductExec, ∃ performed : Fifo,
      ordered.states 0 = run.states 0 ∧ ordered.events 0 = some performed ∧ performed.Serves request ∧
        ordered.Fair ∧ Reschedules ordered run := by
  obtain ⟨later, _, served, emitted, direction, channel, _⟩ := fair 0 request after ready
  have owner : served.subject = request.subject := by simp [Cfsm.Event.subject, direction, channel]
  cases selected : run.nextSelected (fun event => event.subject = request.subject) 0 with
  | none =>
    exact ((Cfsm.Execution.nextSelected_none_iff _ _ _).mp selected
      later (Nat.zero_le _) served emitted owner).elim
  | some picked =>
    obtain ⟨time, performed⟩ := picked
    obtain ⟨_, moved, atRole, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
    obtain ⟨service, firstAfter, readyFirst⟩ := first_actor_services_with (transition := transition) guard ready selected
    have idle (i : Nat) (earlier : i < time) (event : Fifo) (witness : run.events i = some event) :
        performed.subject ≠ event.subject := by
      intro same
      exact earliest i (Nat.zero_le _) earlier event witness (same.symm.trans atRole)
    obtain ⟨ordered, starts, first, _, stillFair, preserves, _⟩ :=
      fair_move_first_earlier_with (Configuration.persistent_with (transition := transition) guard) fair moved idle readyFirst (unique atRole)
    exact ⟨ordered, performed, starts, first, service, stillFair, preserves⟩

/-- An enabled request is served at the start of some fair rescheduling.
For an output this may be a different offered label on the same channel.
A receive still consumes the original head. -/
theorem fair_start_with_service {run : Exec} {request : Fifo} {after : Types}
    (fair : run.Fair) (ready : Configuration.step request (run.states 0) after)
    (unique : ∀ {event first second}, event.subject = request.subject →
      EndpointStep event ((run.states 0).endpoints event.subject) first →
      EndpointStep event ((run.states 0).endpoints event.subject) second → first = second) :
    ∃ ordered : Exec, ∃ performed : Fifo,
      ordered.states 0 = run.states 0 ∧ ordered.events 0 = some performed ∧ performed.Serves request ∧
        ordered.Fair ∧ Reschedules ordered run :=
  fair_start_with_product_service (transition := Local.Step) (fun first second => Local.Step.direction_peer first second) fair ready unique

end Mpst.Scoped.Async
