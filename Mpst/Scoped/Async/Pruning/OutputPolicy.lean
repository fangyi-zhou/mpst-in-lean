import Mpst.Scoped.Async.Execution.Liveness

namespace Mpst.Scoped.Async

open Local.Async (Action)

variable {n : Nat} {Label SortName Control : Type}
variable {transition : EndpointTransition n Label SortName Control}
variable {observe : Local.Observe (Fin n) Label SortName Control}

local notation "L" => Endpoint n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private abbrev Policy (n : Nat) (Label SortName Control : Type) :=
  Fin n → Control → List (Action (Fin n) Label SortName) →
    Action (Fin n) Label SortName → Prop

private abbrev Scheduled (n : Nat) (Label SortName Control : Type) :=
  (Fin n → Control × List (Action (Fin n) Label SortName)) ×
    Cfsm.Queues n (Label × List SortName)

private def project (configuration : Scheduled n Label SortName Control) : Product :=
  ⟨fun role => (configuration.1 role).1, configuration.2⟩

private def policyEndpointStep (allowed : Policy n Label SortName Control) (event : Fifo)
    (before after : Control × List Act) : Prop :=
  transition.onEvent event before.1 after.1 ∧
    (event.direction = .send → allowed event.subject before.1 before.2 (endpointAction event)) ∧
    after.2 = before.2 ++ [endpointAction event]

private def policyStep (allowed : Policy n Label SortName Control) (event : Fifo)
    (before after : Scheduled n Label SortName Control) : Prop :=
  policyEndpointStep (transition := transition) allowed event (before.1 event.subject) (after.1 event.subject) ∧
    (∀ role, role ≠ event.subject → after.1 role = before.1 role) ∧
    Cfsm.QueueStep event before.2 after.2

private theorem policyStep.persistent (guard : transition.SingleGuard) (allowed : Policy n Label SortName Control) : Cfsm.Persistent (policyStep (transition := transition) allowed) := by
  apply Cfsm.persistent_of_product Prod.fst Prod.snd (policyEndpointStep (transition := transition) allowed)
    (fun controls queues => ⟨⟨controls, queues⟩, rfl, rfl⟩) (fun {_ _ _} => Iff.rfl)
  intro first second state left right subject firstStep secondStep
  have ⟨direction, peer⟩ := guard firstStep.1 secondStep.1
  exact Cfsm.Event.key_of_subject_peer direction subject peer

private theorem project_step {allowed : Policy n Label SortName Control} {event : Fifo}
    {before after : Scheduled n Label SortName Control} (moved : policyStep (transition := transition) allowed event before after) :
    ProductStep event (project before) (project after) :=
  ⟨moved.1.1, fun role other => congrArg Prod.fst (moved.2.1 role other), moved.2.2⟩

private def Viable (allowed : Policy n Label SortName Control) : Prop :=
  ∀ role (type : Control) (history : List Act) other,
    (∃ label sorts next, transition .send other label sorts type next) →
      ∃ label sorts next, transition .send other label sorts type next ∧
        allowed role type history ⟨.send, other, label, sorts⟩

private theorem lift_permitted_step {allowed : Policy n Label SortName Control} (viable : Viable (transition := transition) allowed)
    {state : Scheduled n Label SortName Control} {event : Fifo} {after : Product}
    (enabled : ProductStep event (project state) after) :
    ∃ acted next, policyStep (transition := transition) allowed acted state next ∧ acted.Serves event := by
  have lifts {acted : Fifo} {target : Product}
      (moves : ProductStep acted (project state) target)
      (chosen : acted.direction = .send →
        allowed acted.subject (state.1 acted.subject).1 (state.1 acted.subject).2 (endpointAction acted)) :
      ∃ next, policyStep (transition := transition) allowed acted state next := by
    let newControls (role : Fin n) : Control × List Act :=
      (target.endpoints role, if role = acted.subject then (state.1 role).2 ++ [endpointAction acted] else (state.1 role).2)
    refine ⟨⟨newControls, target.queues⟩, ⟨moves.1, chosen, by simp [newControls]⟩, ?_, moves.2.2⟩
    intro role outside
    exact Prod.ext (moves.2.1 role outside) (by simp [newControls, outside])
  obtain ⟨direction, channel, message⟩ := event
  cases direction with
  | receive =>
    obtain ⟨next, moved⟩ := lifts enabled (fun impossible => nomatch impossible)
    exact ⟨_, next, moved, rfl, rfl, fun _ => rfl⟩
  | send =>
    let role := channel.sender
    have ready : ∃ label sorts next, transition .send channel.receiver label sorts (state.1 role).1 next := ⟨_, _, _, enabled.1⟩
    obtain ⟨label, sorts, next, proceeds, permits⟩ := viable role (state.1 role).1 (state.1 role).2 _ ready
    let acted : Fifo := ⟨.send, channel, (label, sorts)⟩
    obtain ⟨after, moved⟩ := Configuration.enabled_of_endpoint_step_with (state := project state) (event := acted) proceeds
      (fun impossible => nomatch impossible)
    obtain ⟨next, follows⟩ := lifts moved (fun _ => permits)
    exact ⟨acted, next, follows, rfl, rfl, fun impossible => nomatch impossible⟩

/-- A fair execution can respect output choices prescribed by each
participant's own history. It suffices to retain an available output
at every exposed send, while every input remains available. -/
theorem exists_fair_respecting_output_policy_with (guard : transition.SingleGuard)
    (before : Product)
    (allowed : Fin n → Control → List Act → Act → Prop)
    (viable : ∀ role (type : Control) (history : List Act) other,
      (∃ label sorts next, transition .send other label sorts type next) →
        ∃ label sorts next, transition .send other label sorts type next ∧
          allowed role type history ⟨.send, other, label, sorts⟩) :
    ∃ run : ProductExec, run.states 0 = before ∧ run.Fair ∧
      ∀ time event, run.events time = some event → event.direction = .send →
        allowed event.subject ((run.states time).endpoints event.subject)
          (endpointTrace event.subject (run.traceBefore time)) (endpointAction event) := by
  let state : Scheduled n Label SortName Control := ⟨fun role => (before.endpoints role, []), before.queues⟩
  have unique : Cfsm.ReceiveUnique (policyStep (transition := transition) allowed) :=
    Cfsm.receiveUnique_of_queueSteps Prod.snd (fun moved => moved.2.2)
  obtain ⟨scheduled, starts, fair⟩ := Cfsm.exists_fair (policyStep.persistent (transition := transition) guard allowed) unique state
  let projected : ProductExec :=
    ⟨fun time => project (scheduled.states time), scheduled.events, fun time => by
      have follows := scheduled.follows time
      cases emits : scheduled.events time with
      | none =>
        simp only [Cfsm.ExecutionStep, emits] at follows ⊢
        refine ⟨congrArg project follows.1, fun event next moves => ?_⟩
        obtain ⟨selected, residual, advances, _⟩ := lift_permitted_step viable moves
        exact follows.2 selected residual advances
      | some event =>
        simp only [Cfsm.ExecutionStep, emits] at follows ⊢
        exact project_step follows⟩
  have stillFair : projected.Fair := by
    intro time event next enabled
    obtain ⟨chosen, skipped, moves, serves⟩ := lift_permitted_step viable enabled
    obtain ⟨later, delayed, actual, fires, key⟩ := fair time chosen skipped moves
    refine ⟨later, delayed, actual, fires, key.1.trans serves.1, key.2.1.trans serves.2.1, ?_⟩
    intro receives
    exact (key.2.2 (serves.1.trans receives)).trans (serves.2.2 receives)
  have history (time : Nat) (role : Fin n) :
      ((scheduled.states time).1 role).2 = endpointTrace role (projected.traceBefore time) := by
    induction time with
    | zero => rw [starts]; rfl
    | succ time ih =>
      rw [Cfsm.Execution.traceBefore_succ, endpointTrace_append, ← ih]
      have follows := scheduled.follows time
      change ((scheduled.states (time + 1)).1 role).2 =
        ((scheduled.states time).1 role).2 ++ endpointTrace role (scheduled.events time).toList
      cases emits : scheduled.events time with
      | none =>
        simp only [Cfsm.ExecutionStep, emits] at follows
        rw [follows.1]
        simp [endpointTrace]
      | some event =>
        simp only [Cfsm.ExecutionStep, emits] at follows
        by_cases active : event.subject = role
        · subst role
          simpa [endpointTrace] using follows.1.2.2
        · rw [follows.2.1 role (Ne.symm active)]
          simp [endpointTrace, active]
  refine ⟨projected, congrArg project starts, stillFair, ?_⟩
  intro time event fires sends
  have moved := Cfsm.Execution.event_step (execution := scheduled) fires
  rw [← history time event.subject]
  exact moved.1.2.1 sends

private def prefersPathOutput (paths : Fin n → Local.Async.Path Act) : Policy n Label SortName Control :=
  fun role type history actual =>
    ∀ action, (∃ tail, paths role = Local.Async.Path.prepend history tail) →
      (paths role).atIndex history.length = some action → action.direction = .send →
      (∃ next, transition .send action.peer action.label action.sorts type next) → actual = action

private theorem prefersPathOutput_viable (guard : transition.SingleGuard) (paths : Fin n → Local.Async.Path Act) :
    Viable (transition := transition) (prefersPathOutput (transition := transition) paths) := by
  classical
  intro role type history peer ready
  obtain ⟨label, sorts, next, ordinary⟩ := ready
  by_cases canFollow : ∃ action, (∃ tail, paths role = Local.Async.Path.prepend history tail) ∧
      (paths role).atIndex history.length = some action ∧ action.direction = .send ∧
      (∃ next, transition .send action.peer action.label action.sorts type next)
  · obtain ⟨action, _, atIndex, direction, next, moves⟩ := canFollow
    have samePeer := (guard moves ordinary).2
    refine ⟨action.label, action.sorts, next, samePeer ▸ moves, ?_⟩
    intro another _ atSame _ _
    obtain rfl := Option.some.inj (atIndex.symm.trans atSame)
    cases action
    cases direction
    cases samePeer
    rfl
  · exact ⟨label, sorts, next, ordinary, fun action earlier atIndex direction moves =>
      (canFollow ⟨action, earlier, atIndex, direction, moves⟩).elim⟩
/-- Follow prescribed outputs as long as a role's local history agrees
with the prescribed path and its next prescribed output is available. -/
theorem exists_fair_preferring_path_outputs_with (guard : transition.SingleGuard) (before : Product)
    (paths : Fin n → Local.Async.Path Act) :
    ∃ run : ProductExec, run.states 0 = before ∧ run.Fair ∧
      ∀ time event action, run.events time = some event → event.direction = .send →
        let history := endpointTrace event.subject (run.traceBefore time)
        (∃ tail, paths event.subject = Local.Async.Path.prepend history tail) →
        (paths event.subject).atIndex history.length = some action →
        action.direction = .send →
        (∃ next, transition .send action.peer action.label action.sorts
          ((run.states time).endpoints event.subject) next) →
        endpointAction event = action := by
  obtain ⟨run, starts, fair, conforms⟩ :=
    exists_fair_respecting_output_policy_with (transition := transition) guard before (prefersPathOutput (transition := transition) paths) (prefersPathOutput_viable (transition := transition) guard paths)
  exact ⟨run, starts, fair, fun time event action emitted sent => conforms time event emitted sent action⟩

/-- The selected output depends only on the role, current endpoint, and its
local history. At an exposed send it honors a legal prescribed output
when available, and otherwise selects some legal output. -/
noncomputable def preferredOutputWith (transition : EndpointTransition n Label SortName Control) (paths : Fin n → Local.Async.Path Act)
    (role : Fin n) (type : Control) (history : List Act) : Option Act := by
  classical
  exact if possible : ∃ action : Act, action.direction = .send ∧
      (∃ next, transition .send action.peer action.label action.sorts type next) ∧
      prefersPathOutput (transition := transition) paths role type history action
    then some possible.choose else none

private theorem preferredOutput_viable (guard : transition.SingleGuard) (paths : Fin n → Local.Async.Path Act) :
    Viable (transition := transition) (fun role type history action => preferredOutputWith transition paths role type history = some action) := by
  classical
  intro role type history peer ready
  obtain ⟨label, sorts, next, moves, prefers⟩ := prefersPathOutput_viable (transition := transition) guard paths role type history peer ready
  have possible : ∃ action : Act, action.direction = .send ∧
      (∃ next, transition .send action.peer action.label action.sorts type next) ∧
      prefersPathOutput (transition := transition) paths role type history action :=
    ⟨⟨.send, peer, label, sorts⟩, rfl, ⟨next, moves⟩, prefers⟩
  unfold preferredOutputWith
  simp only [dite_eq_left possible]
  obtain ⟨direction, ⟨target, selected⟩, _⟩ := possible.choose_spec
  have samePeer := (guard selected moves).2
  refine ⟨possible.choose.label, possible.choose.sorts, target, samePeer ▸ selected, ?_⟩
  apply congrArg some
  generalize possible.choose = action at direction samePeer ⊢
  cases action
  cases direction
  cases samePeer
  rfl

private theorem preferredOutput_prefers {paths : Fin n → Local.Async.Path Act}
    {role : Fin n} {type : Control} {history : List Act} {action : Act}
    (chosen : preferredOutputWith transition paths role type history = some action) :
    prefersPathOutput (transition := transition) paths role type history action := by
  classical
  unfold preferredOutputWith at chosen
  split at chosen
  next possible =>
    obtain rfl := Option.some.inj chosen
    exact possible.choose_spec.2.2
  · cases chosen

/-- Outside the hole, an execution uses the same output selection for
each given endpoint and local history. -/
def UsesPeerOutputsWith (paths : Fin n → Local.Async.Path Act) (run : ProductExec) (hole : Fin n) : Prop :=
  ∀ time event, run.events time = some event → event.direction = .send → event.subject ≠ hole →
    preferredOutputWith transition paths event.subject ((run.states time).endpoints event.subject)
      (endpointTrace event.subject (run.traceBefore time)) = some (endpointAction event)

/-- Keep deterministic output choices for all peers while choosing
the hole's output preference separately. -/
theorem exists_fair_preferring_hole_outputs_with (guard : transition.SingleGuard) (before : Product)
    (paths : Fin n → Local.Async.Path Act) (hole : Fin n) (holePath : Local.Async.Path Act) :
    ∃ run : ProductExec, run.states 0 = before ∧ run.Fair ∧ UsesPeerOutputsWith paths run hole ∧
      ∀ time event action, run.events time = some event → event.direction = .send →
        event.subject = hole →
        let history := endpointTrace event.subject (run.traceBefore time)
        (∃ tail, holePath = Local.Async.Path.prepend history tail) →
        holePath.atIndex history.length = some action →
        action.direction = .send →
        (∃ next, transition .send action.peer action.label action.sorts
          ((run.states time).endpoints event.subject) next) →
        endpointAction event = action := by
  let allowed : Policy n Label SortName Control := fun role type history action =>
    if role = hole then prefersPathOutput (transition := transition) (fun _ => holePath) role type history action
    else preferredOutputWith transition paths role type history = some action
  have viable : Viable (transition := transition) allowed := by
    intro role type history peer ready
    by_cases atHole : role = hole
    · simpa only [allowed, ite_eq_left atHole] using
        prefersPathOutput_viable (transition := transition) guard (fun _ => holePath) role type history peer ready
    · simpa only [allowed, ite_eq_right atHole] using preferredOutput_viable (transition := transition) guard paths role type history peer ready
  obtain ⟨run, starts, fair, conforms⟩ := exists_fair_respecting_output_policy_with (transition := transition) guard before allowed viable
  refine ⟨run, starts, fair, ?_, ?_⟩
  · intro time event emitted sends outside
    simpa only [allowed, ite_eq_right outside] using conforms time event emitted sends
  · intro time event action emitted sends atHole
    have prefers := conforms time event emitted sends
    simp only [allowed, ite_eq_left atHole] at prefers
    exact prefers action

private theorem head_after_prepend (history : List Act) (tail : Local.Async.Path Act) :
    (Local.Async.Path.prepend history tail).atIndex history.length = tail.atIndex 0 := by
  induction history with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- At any common local history, an unchanged participant's output copies
the replacement's next action if the replacement has one. -/
def CopiesPeerOutputs (reference run : ProductExec) (hole : Fin n) : Prop :=
  ∀ time tested (event actual : Fifo),
    reference.events time = some event → run.events tested = some actual →
    event.subject = actual.subject → event.subject ≠ hole →
    endpointTrace event.subject (reference.traceBefore time) =
      endpointTrace event.subject (run.traceBefore tested) →
    event.direction = .send → endpointAction event = endpointAction actual

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

private theorem copiesPeerOutputs_of_preference_with {reference replacement : ProductExec} {hole : Fin n}
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (replacement.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (prioritizes : ∀ time event, reference.events time = some event → event.direction = .send →
      event.subject ≠ hole →
      prefersPathOutput (transition := transition) (fun role => endpointPath replacement role 0) event.subject
        ((reference.states time).endpoints event.subject)
        (endpointTrace event.subject (reference.traceBefore time)) (endpointAction event)) :
    CopiesPeerOutputs reference replacement hole := by
  intro time tested event actual fires emitted owner outside sameHistory sends
  have sameInitial : (reference.states 0).endpoints event.subject =
      (replacement.states 0).endpoints event.subject := sameTypes event.subject outside
  have predicts :=
    endpoint_eq_of_same_trace_with functional steps (run := reference) (reference := replacement)
      sameInitial (valid event.subject outside) sameHistory
  have moved := (Cfsm.Execution.event_step emitted).1
  rw [← owner, ← predicts] at moved
  have direction : actual.direction = .send :=
    ((steps.mpr moved).direction_peer functional (steps.mpr (Cfsm.Execution.event_step fires).1)).1.trans sends
  have follows := endpointPath_prepend_traceBefore replacement event.subject tested
  have head : (endpointPath replacement event.subject tested).atIndex 0 = some (endpointAction actual) :=
    endpointPath_head_of_fired emitted owner.symm
  refine prioritizes time event fires sends outside (endpointAction actual)
    ⟨endpointPath replacement event.subject tested, ?_⟩ ?_ direction
    ⟨(replacement.states (tested + 1)).endpoints event.subject, ?_⟩
  · rwa [sameHistory]
  · change (endpointPath replacement event.subject 0).atIndex _ = _
    rw [sameHistory, follows, head_after_prepend]
    exact head
  · have actualStep : transition actual.direction (peer actual) actual.message.1 actual.message.2
        ((reference.states time).endpoints event.subject) ((replacement.states (tested + 1)).endpoints event.subject) :=
      moved
    rw [direction] at actualStep
    exact actualStep

/-- A fair reference can copy a replacement's output choices at every
unchanged role while the two local histories agree. A divergence at a
shared local history therefore has to come from an input. -/
theorem exists_fair_copying_peer_outputs_with (before : Product) (replacement : ProductExec) (hole : Fin n)
    (sameTypes : ∀ role, role ≠ hole → before.endpoints role = (replacement.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous (before.endpoints role)) :
    ∃ reference : ProductExec, reference.states 0 = before ∧ reference.Fair ∧
      CopiesPeerOutputs reference replacement hole := by
  obtain ⟨reference, starts, fair, prioritizes⟩ :=
    exists_fair_preferring_path_outputs_with (transition := transition) (Local.Observe.StepIff.single_guard steps functional) before (fun role => endpointPath replacement role 0)
  refine ⟨reference, starts, fair, copiesPeerOutputs_of_preference_with functional steps ?_ ?_ ?_⟩
  · simpa only [starts] using sameTypes
  · simpa only [starts] using valid
  · exact fun time event fires sends _ action => prioritizes time event action fires sends

/-- A fixed selection that prefers the replacement paths copies
its peers' outputs at every shared local history. -/
theorem UsesPeerOutputsWith.copiesReplacement {reference replacement : ProductExec} {hole : Fin n}
    (uses : UsesPeerOutputsWith (fun role => endpointPath replacement role 0) reference hole)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (replacement.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role)) :
    CopiesPeerOutputs reference replacement hole :=
  copiesPeerOutputs_of_preference_with functional steps sameTypes valid fun time event fires sends outside =>
    preferredOutput_prefers (uses time event fires sends outside)

/-- Two executions using the same selected output at each peer have
matching peer outputs whenever their local histories coincide. -/
theorem UsesPeerOutputsWith.copies {paths : Fin n → Local.Async.Path Act}
    {reference run : ProductExec} {hole : Fin n}
    (usesReference : UsesPeerOutputsWith paths reference hole) (usesRun : UsesPeerOutputsWith paths run hole)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role)) :
    CopiesPeerOutputs reference run hole := by
  intro time tested event actual fires emitted owner outside sameHistory sends
  have predicts := endpoint_eq_of_same_trace_with functional steps (run := reference) (reference := run)
    (sameTypes event.subject outside) (valid event.subject outside) sameHistory
  have moved := (Cfsm.Execution.event_step emitted).1
  rw [← owner, ← predicts] at moved
  have direction : actual.direction = .send :=
    ((steps.mpr moved).direction_peer functional (steps.mpr (Cfsm.Execution.event_step fires).1)).1.trans sends
  have first := usesReference time event fires sends outside
  have second := usesRun tested actual emitted direction (owner ▸ outside)
  rw [← owner] at second
  rw [predicts, sameHistory, second] at first
  exact (Option.some.inj first).symm

end Observed

noncomputable def preferredOutput (paths : Fin n → Local.Async.Path Act)
    (role : Fin n) (type : L) (history : List Act) : Option Act :=
  preferredOutputWith Local.Step paths role type history

abbrev UsesPeerOutputs (paths : Fin n → Local.Async.Path Act) (run : Exec) (hole : Fin n) : Prop :=
  UsesPeerOutputsWith (transition := Local.Step) paths run hole

theorem exists_fair_respecting_output_policy
    (before : Types)
    (allowed : Fin n → L → List Act → Act → Prop)
    (viable : ∀ role (type : L) (history : List Act) other,
      Local.Ready type .send other →
        ∃ label sorts next, Local.Step .send other label sorts type next ∧
          allowed role type history ⟨.send, other, label, sorts⟩) :
    ∃ run : Exec, run.states 0 = before ∧ run.Fair ∧
      ∀ time event, run.events time = some event → event.direction = .send →
        allowed event.subject ((run.states time).endpoints event.subject)
          (endpointTrace event.subject (run.traceBefore time)) (endpointAction event) :=
  exists_fair_respecting_output_policy_with (transition := Local.Step)
    (fun first second => Local.Step.direction_peer first second) before allowed viable

theorem exists_fair_preferring_path_outputs (before : Types)
    (paths : Fin n → Local.Async.Path Act) :
    ∃ run : Exec, run.states 0 = before ∧ run.Fair ∧
      ∀ time event action, run.events time = some event → event.direction = .send →
        let history := endpointTrace event.subject (run.traceBefore time)
        (∃ tail, paths event.subject = Local.Async.Path.prepend history tail) →
        (paths event.subject).atIndex history.length = some action →
        action.direction = .send →
        (∃ next, Local.Step .send action.peer action.label action.sorts
          ((run.states time).endpoints event.subject) next) →
        endpointAction event = action :=
  exists_fair_preferring_path_outputs_with (transition := Local.Step)
    (fun first second => Local.Step.direction_peer first second) before paths

theorem exists_fair_preferring_hole_outputs (before : Types)
    (paths : Fin n → Local.Async.Path Act) (hole : Fin n) (holePath : Local.Async.Path Act) :
    ∃ run : Exec, run.states 0 = before ∧ run.Fair ∧ UsesPeerOutputs paths run hole ∧
      ∀ time event action, run.events time = some event → event.direction = .send →
        event.subject = hole →
        let history := endpointTrace event.subject (run.traceBefore time)
        (∃ tail, holePath = Local.Async.Path.prepend history tail) →
        holePath.atIndex history.length = some action →
        action.direction = .send →
        (∃ next, Local.Step .send action.peer action.label action.sorts
          ((run.states time).endpoints event.subject) next) →
        endpointAction event = action :=
  exists_fair_preferring_hole_outputs_with (transition := Local.Step)
    (fun first second => Local.Step.direction_peer first second) before paths hole holePath

theorem exists_fair_copying_peer_outputs (before : Types) (replacement : Exec) (hole : Fin n)
    (sameTypes : ∀ role, role ≠ hole → before.endpoints role = (replacement.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous (before.endpoints role)) :
    ∃ reference : Exec, reference.states 0 = before ∧ reference.Fair ∧
      CopiesPeerOutputs reference replacement hole :=
  exists_fair_copying_peer_outputs_with Local.observes_functional Local.observes_step_iff
    before replacement hole sameTypes (fun role outside => (valid role outside).observed)

theorem UsesPeerOutputs.copiesReplacement {reference replacement : Exec} {hole : Fin n}
    (uses : UsesPeerOutputs (fun role => endpointPath replacement role 0) reference hole)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (replacement.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role)) :
    CopiesPeerOutputs reference replacement hole :=
  UsesPeerOutputsWith.copiesReplacement Local.observes_functional Local.observes_step_iff
    uses sameTypes (fun role outside => (valid role outside).observed)

theorem UsesPeerOutputs.copies {paths : Fin n → Local.Async.Path Act}
    {reference run : Exec} {hole : Fin n}
    (usesReference : UsesPeerOutputs paths reference hole) (usesRun : UsesPeerOutputs paths run hole)
    (sameTypes : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role)) :
    CopiesPeerOutputs reference run hole :=
  UsesPeerOutputsWith.copies Local.observes_functional Local.observes_step_iff
    usesReference usesRun sameTypes (fun role outside => (valid role outside).observed)


end Mpst.Scoped.Async
