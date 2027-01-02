import Mpst.Scoped.Async.Execution.Replay

namespace Mpst.Scoped.Async

open Local.Async (Action Path)

variable {n : Nat} {Label SortName State Control : Type}
variable {step : FifoEvent n Label SortName → State → State → Prop}
variable {transition : EndpointTransition n Label SortName Control}
variable {observe : Local.Observe (Fin n) Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "LocalMove" => EndpointTransition.onAction transition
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

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include steps

private theorem unambiguous_after_step_with {before after : Product} {event : Fifo}
    (valid : ∀ role, observe.Unambiguous (before.endpoints role))
    (moved : ProductStep event before after) :
    ∀ role, observe.Unambiguous (after.endpoints role) := by
  intro role
  by_cases active : role = event.subject
  · subst role
    exact (valid event.subject).step (steps.mpr moved.1)
  · rw [moved.2.1 role active]
    exact valid role

include functional

private theorem fair_front_of_prescribed_path_with {run : ProductExec} {event : Fifo} {after : Product}
    {paths : Fin n → Path Act}
    (fair : run.Fair) (move : ProductStep event (run.states 0) after)
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (covers : ∀ role, (paths role).Extends (endpointPath run role 0))
    (prescribed : (paths event.subject).atIndex 0 = some (endpointAction event)) :
    ∃ ordered : ProductExec, ordered.states 0 = run.states 0 ∧
      ordered.states 1 = after ∧ ordered.events 0 = some event ∧ ordered.Fair ∧ Reschedules ordered run := by
  obtain ⟨ordered, actual, starts, fires, serves, fairOrdered, schedules⟩ :=
    fair_start_with_product_service (transition := transition) (Local.Observe.StepIff.single_guard steps functional) fair move
      (fun {performed} {_ _} _ left right => (valid performed.subject).step_unique functional (steps.mpr left) (steps.mpr right))
  have role : actual.subject = event.subject := by simp [Cfsm.Event.subject, serves.1, serves.2.1]
  have appeared := endpointPath_head_of_fired fires role
  rw [schedules.endpointPath_eq] at appeared
  have saw := covers _ _ _ appeared
  have exactEvent := same_event_of_service serves (Option.some.inj (saw.symm.trans prescribed))
  subst actual
  have step : ProductStep event (run.states 0) (ordered.states 1) :=
    starts ▸ Cfsm.Execution.event_step fires
  have next := Configuration.stepWith_unique_of
    (fun left right => (valid event.subject).step_unique functional (steps.mpr left) (steps.mpr right)) step move
  exact ⟨ordered, starts, next, fires, fairOrdered, schedules⟩

/-- If a finite run follows the same prescribed per-role paths as a fair
execution, the fair execution eventually contains every local prefix of
that finite run. The two interleavings may differ. -/
theorem fair_contains_compatible_prefixes_with {run : ProductExec} {before after : Product} {trace : List Fifo}
    {paths : Fin n → Path Act}
    (fair : run.Fair) (starts : run.states 0 = before) (trial : Run ProductStep trace before after)
    (valid : ∀ role, observe.Unambiguous (before.endpoints role))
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
      fair_front_of_prescribed_path_with functional steps fair (starts.symm ▸ move)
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
      ih (stillFair.suffix 1) continues (unambiguous_after_step_with steps valid move) extendsLater compatibleLater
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

end Observed

theorem fair_contains_compatible_prefixes {run : Exec} {before after : Types} {trace : List Fifo}
    {paths : Fin n → Path Act}
    (fair : run.Fair) (starts : run.states 0 = before) (trial : Run Configuration.step trace before after)
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (covers : ∀ role, (paths role).Extends (endpointPath run role 0))
    (compatible : ∀ role, ∃ tail, paths role = Path.prepend (endpointTrace role trace) tail) :
    ∃ time, ∀ role, endpointTrace role trace <+: endpointTrace role (run.traceBefore time) :=
  fair_contains_compatible_prefixes_with Local.observes_functional Local.observes_step_iff
    fair starts trial (fun role => (valid role).observed) covers compatible

private theorem prefix_through {A : Type} {path : Path A} {index : Nat} {action : A}
    (observed : path.atIndex index = some action) :
    ∃ front tail, front.length = index ∧ path = Path.prepend front (.cons action tail) := by
  induction index generalizing path with
  | zero => exact ⟨[], path.tail, rfl, Path.eq_cons observed⟩
  | succ index ih =>
    cases first : path.atIndex 0 with
    | none =>
      rw [Path.eq_end first] at observed
      cases observed
    | some head =>
      obtain ⟨front, tail, count, remains⟩ := ih (path := path.tail) observed
      exact ⟨head :: front, tail, by simp [count], (Path.eq_cons first).trans (congrArg (Path.cons head) remains)⟩

private theorem path_at_end_of_prefix {A : Type} (front : List A) (action : A) (tail : Path A) :
    (Path.prepend front (.cons action tail)).atIndex front.length = some action := by
  induction front with
  | nil => rfl
  | cons _ _ ih => exact ih

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include steps

private theorem local_run_of_observations_with {trace : List Act} {before after : Control}
    (observed : Local.Async.FollowTrace observe trace before after) :
    Run LocalMove
      trace before after := by
  induction observed with
  | empty => exact .empty
  | cons moved _ ih => exact .cons (steps.mp moved) ih

include functional

/-- A fair replacement that agrees so far with a prescribed refined path
executes that full path when the reference execution supplies compatible
peer paths. Each prescribed action is justified by a finite FIFO replay. -/
theorem endpointPath_eq_of_refined_extension_with {run reference : ProductExec} {hole : Fin n}
    {path : Path Act} (fair : run.Fair)
    (queues : (run.states 0).queues = (reference.states 0).queues)
    (samePeers : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (follows : Local.Async.Follows observe ((run.states 0).endpoints hole) path)
    (related : Local.Async.Refines path (endpointPath reference hole 0))
    (coversHole : path.Extends (endpointPath run hole 0))
    (coversPeers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0)) :
    endpointPath run hole 0 = path := by
  let paths (role : Fin n) := if role = hole then path else endpointPath reference role 0
  have covered (role : Fin n) : (paths role).Extends (endpointPath run role 0) := by
    by_cases atHole : role = hole
    · subst role
      simpa only [paths, ite_true] using coversHole
    · simpa only [paths, ite_eq_right atHole] using coversPeers role atHole
  apply Path.ext
  funext index
  cases seen : path.atIndex index with
  | none =>
    cases actual : (endpointPath run hole 0).atIndex index with
    | none => rfl
    | some action =>
      have present := coversHole index action actual
      rw [seen] at present
      cases present
  | some action =>
    obtain ⟨front, tail, length, complete⟩ := prefix_through seen
    have split : path = Path.prepend (front ++ [action]) tail := by
      rw [complete, Path.prepend_append]
      rfl
    obtain ⟨after, observed, _⟩ := Local.Async.Follows.split_prefix (split ▸ follows)
    obtain ⟨time, first, remaining, cut, reached, _, traceEq, _, _, peerOrder, _⟩ :=
      exists_replay_cut_of_refined_execution_with queues samePeers (local_run_of_observations_with steps observed) (split ▸ related)
    have compatible (role : Fin n) : ∃ suffix, paths role = Path.prepend (endpointTrace role first) suffix := by
      by_cases atHole : role = hole
      · subst role
        exact ⟨tail, by simpa only [paths, ite_true, traceEq] using split⟩
      · have referencePath := endpointPath_prepend_traceBefore reference role time
        rw [← peerOrder role atHole, endpointTrace_append, Path.prepend_append] at referencePath
        exact ⟨_, by simpa only [paths, ite_eq_right atHole] using referencePath⟩
    obtain ⟨afterTime, localPrefix⟩ :=
      fair_contains_compatible_prefixes_with functional steps fair rfl reached valid covered compatible
    obtain ⟨extra, comesBefore⟩ := localPrefix hole
    rw [traceEq] at comesBefore
    have eqPath := endpointPath_prepend_traceBefore run hole afterTime
    rw [← comesBefore, Path.prepend_append, Path.prepend_append] at eqPath
    rw [← length, eqPath]
    exact path_at_end_of_prefix _ _ _

end Observed

theorem endpointPath_eq_of_refined_extension {run reference : Exec} {hole : Fin n}
    {path : Path Act} (fair : run.Fair)
    (queues : (run.states 0).queues = (reference.states 0).queues)
    (samePeers : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (follows : Local.Async.Follows Local.observes ((run.states 0).endpoints hole) path)
    (related : Local.Async.Refines path (endpointPath reference hole 0))
    (coversHole : path.Extends (endpointPath run hole 0))
    (coversPeers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0)) :
    endpointPath run hole 0 = path :=
  endpointPath_eq_of_refined_extension_with Local.observes_functional Local.observes_step_iff
    fair queues samePeers (fun role => (valid role).observed) follows related coversHole coversPeers

/-- A path that contains every finite local execution trace extends the
participant's whole executed path. -/
theorem endpointPath_extends_of_prefixes {run : Cfsm.Execution step} {role : Fin n} {path : Path Act}
    (prefixes : ∀ time, ∃ tail, path = Path.prepend (endpointTrace role (run.traceBefore time)) tail) :
    path.Extends (endpointPath run role 0) := by
  intro index action seen
  obtain ⟨front, tail, length, complete⟩ := prefix_through seen
  have split : endpointPath run role 0 = Path.prepend (front ++ [action]) tail := by
    rw [complete, Path.prepend_append]
    rfl
  obtain ⟨tested, _, projected, _⟩ := endpointPath_prefix_cut split
  obtain ⟨remains, covered⟩ := prefixes tested
  have trace : endpointTrace role (run.traceBefore tested) = front ++ [action] := projected
  rw [← length, covered, trace, Path.prepend_append]
  exact path_at_end_of_prefix _ _ _

/-- If the finite endpoint traces of one execution occur cofinally in
another, its whole endpoint path is a prefix of the other path. -/
theorem endpointPath_extends_of_cofinal_traces {run reference : Cfsm.Execution step} {role : Fin n}
    (cofinal : ∀ time, ∃ later, endpointTrace role (reference.traceBefore time) <+:
      endpointTrace role (run.traceBefore later)) :
    (endpointPath run role 0).Extends (endpointPath reference role 0) := by
  apply endpointPath_extends_of_prefixes
  intro tested
  obtain ⟨time, extra, atTime⟩ := cofinal tested
  have whole := endpointPath_prepend_traceBefore run role time
  rw [← atTime, Path.prepend_append] at whole
  exact ⟨_, whole⟩

end Mpst.Scoped.Async
