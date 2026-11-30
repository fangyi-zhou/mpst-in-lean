import Mpst.Scoped.AsyncExecutionReplay

namespace Mpst.Scoped.Async

open Local.Async (Action Path)

variable {n : Nat} {Label SortName : Type}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private theorem same_event_of_service {actual expected : Fifo} (serves : actual.Serves expected)
    (same : endpointAction actual = endpointAction expected) : actual = expected := by
  obtain ⟨firstDir, firstChannel, firstPayload⟩ := actual
  obtain ⟨lastDir, lastChannel, lastPayload⟩ := expected
  obtain ⟨direction, channel, _⟩ := serves
  cases direction
  cases channel
  have payload : firstPayload = lastPayload :=
    Prod.ext (congrArg Action.label same) (congrArg Action.sorts same)
  cases payload
  rfl

private theorem unambiguous_after_step {before after : Types} {event : Fifo}
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (moved : Configuration.step event before after) :
    ∀ role, Local.Unambiguous (after.endpoints role) := by
  intro role
  by_cases active : role = event.subject
  · subst role
    exact (valid event.subject).step moved.1
  · rw [moved.2.1 role active]
    exact valid role

private theorem fair_front_of_prescribed_path {run : Exec} {event : Fifo} {after : Types}
    {paths : Fin n → Path Act}
    (fair : run.Fair) (move : Configuration.step event (run.states 0) after)
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (covers : ∀ role, (paths role).Extends (endpointPath run role 0))
    (prescribed : (paths event.subject).atIndex 0 = some (endpointAction event)) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧
      ordered.states 1 = after ∧ ordered.events 0 = some event ∧ ordered.Fair ∧ Reschedules ordered run := by
  obtain ⟨ordered, actual, starts, fires, serves, fairOrdered, schedules⟩ :=
    fair_start_with_service fair move
      (fun {performed} {_ _} _ left right => (valid performed.subject).step_unique left right)
  have role : actual.subject = event.subject := by simp [Cfsm.Event.subject, serves.1, serves.2.1]
  have appeared := endpointPath_head_of_fired fires role
  rw [schedules.endpointPath_eq] at appeared
  have saw := covers _ _ _ appeared
  have exactEvent := same_event_of_service serves (Option.some.inj (saw.symm.trans prescribed))
  subst actual
  have step : Configuration.step event (run.states 0) (ordered.states 1) :=
    starts ▸ Cfsm.Execution.event_step fires
  exact ⟨ordered, starts, Configuration.step_unique_of (valid event.subject).step_unique step move,
    fires, fairOrdered, schedules⟩

/-- If a finite run follows the same prescribed per-role paths as a fair
execution, the fair execution eventually contains every local prefix of
that finite run. The two interleavings may differ. -/
theorem fair_contains_compatible_prefixes {run : Exec} {before after : Types} {trace : List Fifo}
    {paths : Fin n → Path Act}
    (fair : run.Fair) (starts : run.states 0 = before) (trial : Run Configuration.step trace before after)
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (covers : ∀ role, (paths role).Extends (endpointPath run role 0))
    (compatible : ∀ role, ∃ tail, paths role = Path.prepend (endpointTrace role trace) tail) :
    ∃ time, ∀ role, endpointTrace role trace <+: endpointTrace role (run.traceBefore time) := by
  induction trial generalizing run paths with
  | empty => exact ⟨0, fun _ => List.nil_prefix⟩
  | @cons event source middle remaining finish move _ ih =>
    have first : (paths event.subject).atIndex 0 = some (endpointAction event) := by
      obtain ⟨tail, shape⟩ := compatible event.subject
      rw [shape]
      simp [endpointTrace]
    obtain ⟨ordered, _, continues, fired, stillFair, same⟩ :=
      fair_front_of_prescribed_path fair (starts.symm ▸ move)
        (fun role => starts.symm ▸ valid role) covers first
    let later := ordered.suffix 1
    let residual (role : Fin n) := if role = event.subject then (paths role).tail else paths role
    have one : ordered.traceBefore 1 = [event] := by
      rw [Cfsm.Execution.traceBefore_succ ordered 0, fired]
      rfl
    have slice (role : Fin n) :
        endpointPath ordered role 0 = Path.prepend (endpointTrace role [event]) (endpointPath later role 0) := by
      rw [show endpointPath later role 0 = endpointPath ordered role 1 from endpointPath_suffix ordered role 1 0,
        ← one, ← endpointPath_prepend_traceBefore]
    have extendsLater (role : Fin n) : (residual role).Extends (endpointPath later role 0) := by
      intro index action present
      by_cases active : role = event.subject
      · subst role
        have original : (endpointPath run event.subject 0).atIndex (index + 1) = some action := by
          rw [← same.endpointPath_eq, slice]
          simp only [endpointTrace, List.filterMap_cons, ite_true, List.filterMap_nil, Path.prepend_cons,
            Path.prepend_nil]
          exact present
        have matched := covers _ _ _ original
        simpa only [residual, ite_true] using
          (show (paths event.subject).tail.atIndex index = some action from matched)
      · have unchanged : endpointPath run role 0 = endpointPath later role 0 := by
          rw [← same.endpointPath_eq, slice]
          simp only [endpointTrace, List.filterMap_cons, ite_eq_right (Ne.symm active), List.filterMap_nil,
            Path.prepend_nil]
        simpa only [residual, ite_eq_right active] using covers role index action (unchanged.symm ▸ present)
    have compatibleLater (role : Fin n) :
        ∃ tail, residual role = Path.prepend (endpointTrace role remaining) tail := by
      obtain ⟨tail, equation⟩ := compatible role
      change paths role = Path.prepend (endpointTrace role ([event] ++ remaining)) tail at equation
      rw [endpointTrace_append, Path.prepend_append] at equation
      refine ⟨tail, ?_⟩
      by_cases active : role = event.subject
      · subst role
        simpa only [residual, ite_true, endpointTrace, List.filterMap_cons, List.filterMap_nil,
          Path.prepend_cons, Path.prepend_nil, Path.cons_tail] using congrArg Path.tail equation
      · simpa only [residual, ite_eq_right active, endpointTrace, List.filterMap_cons, List.filterMap_nil,
          ite_eq_right (Ne.symm active), Path.prepend_nil] using equation
    obtain ⟨cut, atCut⟩ :=
      ih (stillFair.suffix 1) continues (unambiguous_after_step valid move) extendsLater compatibleLater
    have included (role : Fin n) : endpointTrace role (event :: remaining) <+:
        endpointTrace role (ordered.traceBefore (1 + cut)) := by
      change endpointTrace role ([event] ++ remaining) <+: _
      rw [Cfsm.Execution.traceBefore_add, endpointTrace_append, endpointTrace_append, one]
      obtain ⟨tail, equation⟩ := atCut role
      exact ⟨tail, by rw [List.append_assoc, equation]⟩
    obtain ⟨shared, traceEq, suffix⟩ := same
    let time := max shared (1 + cut)
    have atTime := (Reschedules.after traceEq suffix (i := time) (Nat.le_max_left shared (1 + cut))).1
    refine ⟨time, fun role => ?_⟩
    rw [← atTime role]
    exact (included role).trans ((ordered.traceBefore_prefix (Nat.le_max_right _ _)).filterMap _)

end Mpst.Scoped.Async
