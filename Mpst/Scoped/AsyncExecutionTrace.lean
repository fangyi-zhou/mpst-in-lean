import Mpst.Scoped.AsyncPruningProperties
import Mpst.Scoped.AsyncPruningSchedule
import Mpst.Scoped.FifoExecutionPath
import Mpst.Scoped.CharacteristicGlobal

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName State Control : Type}
variable {transition : EndpointTransition n Label SortName Control}
variable {step : FifoEvent n Label SortName → State → State → Prop}

local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Env" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep

/-- An endpoint action becomes enabled in the FIFO product when its queue
prerequisite holds. Sends have no queue prerequisite. -/
theorem Configuration.enabled_of_endpoint_step_with {state : Product} {event : Fifo} {next : Control}
    (localMove : transition event.direction (peer event) event.message.1 event.message.2 (state.endpoints event.subject) next)
    (queued : event.direction = .receive → ∃ rest, state.queues event.channel = event.message :: rest) :
    ∃ residual, ProductStep event state residual := by
  obtain ⟨buffers, advances⟩ := Cfsm.QueueStep.exists_of_enabled event state.queues queued
  let endpoints role := if role = event.subject then next else state.endpoints role
  refine ⟨⟨endpoints, buffers⟩, ?_, ?_, advances⟩
  · simpa [endpoints] using localMove
  · intro role idle
    simp [endpoints, idle]

/-- An endpoint action becomes enabled in the FIFO product when its queue
prerequisite holds. Sends have no queue prerequisite. -/
theorem Configuration.enabled_of_endpoint_step {state : Env} {event : Fifo} {next : Endpoint n Label SortName}
    (localMove : EndpointStep event (state.endpoints event.subject) next)
    (queued : event.direction = .receive → ∃ rest, state.queues event.channel = event.message :: rest) :
    ∃ residual, Configuration.step event state residual :=
  Configuration.enabled_of_endpoint_step_with localMove queued

/-- Functional endpoint observations admit fair executions in the exact
FIFO product. -/
theorem Configuration.exists_fair_observed
    {observe : Local.Observe (Fin n) Label SortName Control}
    (functional : observe.Functional) (state : Product) :
    ∃ run : Cfsm.Execution (Configuration.stepWith (Local.ObservedStep observe)),
      run.states 0 = state ∧ run.Fair :=
  Cfsm.exists_fair
    (Configuration.persistent_with (transition := Local.ObservedStep observe) (Local.ObservedStep.direction_peer functional))
    Configuration.receiveUnique_with state

/-- The executed local actions of one participant, in the order in which
they occurred. The path ends if the participant takes no further steps,
even if it still has an exposed input. -/
noncomputable def endpointPath (run : Cfsm.Execution step) (role : Fin n) (start : Nat) : Local.Async.Path Act :=
  run.projectedPath (fun event => event.subject = role) endpointAction start

theorem endpoint_idle {run : ProductExec} {role : Fin n} {start stop : Nat}
    (bounded : start ≤ stop)
    (inactive : ∀ index, start ≤ index → index < stop →
      ∀ (event : Fifo), run.events index = some event → event.subject ≠ role) :
    (run.states stop).endpoints role = (run.states start).endpoints role :=
  Cfsm.Execution.component_eq_of_idle (fun state => state.endpoints role) (fun event => event.subject = role)
    (fun moved outside => moved.2.1 role (Ne.symm outside)) bounded inactive

theorem endpointPath_step_with {run : ProductExec} {role : Fin n} {start index : Nat} {event : Fifo}
    (selected : run.nextSelected (fun event => event.subject = role) start = some (index, event)) :
    (endpointPath run role start).atIndex 0 = some (endpointAction event) ∧
      transition event.direction (peer event) event.message.1 event.message.2
        ((run.states start).endpoints role) ((run.states (index + 1)).endpoints role) ∧
      (endpointPath run role start).tail = endpointPath run role (index + 1) := by
  have next := Cfsm.Execution.nextSelected_spec selected
  have idle := endpoint_idle next.1 next.2.2.2
  have shape : endpointPath run role start =
      Local.Async.Path.cons (endpointAction event) (endpointPath run role (index + 1)) :=
    Cfsm.Execution.projectedPath_cons_selected selected
  have step := (Cfsm.Execution.event_step next.2.1).1
  rw [next.2.2.1, idle] at step
  exact ⟨congrArg (·.atIndex 0) shape, step, by
    simpa only [Local.Async.Path.cons_tail] using congrArg Local.Async.Path.tail shape⟩

theorem endpointPath_step {run : Exec} {role : Fin n} {start index : Nat} {event : Fifo}
    (selected : run.nextSelected (fun event => event.subject = role) start = some (index, event)) :
    (endpointPath run role start).atIndex 0 = some (endpointAction event) ∧
      EndpointStep event ((run.states start).endpoints role) ((run.states (index + 1)).endpoints role) ∧
      (endpointPath run role start).tail = endpointPath run role (index + 1) :=
  endpointPath_step_with selected

theorem endpointPath_ended_iff {run : Cfsm.Execution step} {role : Fin n} {start : Nat} :
    (endpointPath run role start).atIndex 0 = none ↔
      run.nextSelected (fun event => event.subject = role) start = none :=
  Cfsm.Execution.projectedPath_ended_iff

/-- A role with no future scheduled actions has no enabled step at any
subsequent state of a fair FIFO execution. -/
theorem no_enabled_of_endpointPath_ended {run : Cfsm.Execution step} {role : Fin n} {start : Nat}
    (fair : run.Fair) (ended : (endpointPath run role start).atIndex 0 = none)
    {index : Nat} (later : start ≤ index) {event : Fifo} {after : State}
    (owned : event.subject = role) : ¬ step event (run.states index) after := by
  intro ready
  obtain ⟨j, delayed, dispatched, scheduled, direction, channel, _⟩ := fair index event after ready
  have same : dispatched.subject = role := by
    simpa only [Cfsm.Event.subject, direction, channel] using owned
  have absent := (Cfsm.Execution.nextSelected_none_iff run (fun e => e.subject = role) start).mp
    (endpointPath_ended_iff.mp ended)
  exact absent j (Nat.le_trans later delayed) dispatched scheduled same

/-- If a role actually terminates when its projected execution ends,
its executed actions form a maximal path of the local endpoint. -/
theorem endpointPath_follows_with
    {observe : Local.Observe (Fin n) Label SortName Control}
    (observed : ∀ {direction other label sorts before after}, transition direction other label sorts before after →
      Local.ObservedStep observe direction other label sorts before after)
    (run : ProductExec) (role : Fin n)
    (terminates : ∀ start, (endpointPath run role start).atIndex 0 = none →
      observe ((run.states start).endpoints role) .end) (start : Nat) :
    Local.Async.Follows observe ((run.states start).endpoints role) (endpointPath run role start) := by
  let related := fun state path =>
    ∃ i, state = (run.states i).endpoints role ∧ path = endpointPath run role i
  apply Local.Async.Follows.coinduct observe related ?_ _ _ ⟨start, rfl, rfl⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  cases selected : run.nextSelected (fun e => e.subject = role) i with
  | none =>
    have ended := endpointPath_ended_iff.mpr selected
    exact .inl ⟨ended, terminates i ended⟩
  | some found =>
    obtain ⟨j, event⟩ := found
    obtain ⟨head, localMove, tail⟩ := endpointPath_step_with selected
    exact .inr ⟨endpointAction event, _, head, observed localMove,
      j + 1, rfl, tail⟩

/-- If a role actually terminates when its projected execution ends,
its executed actions form a maximal path of the local endpoint. -/
theorem endpointPath_follows (run : Exec) (role : Fin n)
    (terminates : ∀ start, (endpointPath run role start).atIndex 0 = none →
      Local.observes ((run.states start).endpoints role) .end) (start : Nat) :
    Local.Async.Follows Local.observes ((run.states start).endpoints role) (endpointPath run role start) :=
  endpointPath_follows_with (fun moved => Local.observes_step_iff.mpr moved) run role terminates start

/-- The projection of a live fair run is maximal at every participant.
Fairness excludes an exposed send once the role stops, and liveness
excludes an exposed receive. -/
theorem endpointPath_follows_of_live_with {observe : Local.Observe (Fin n) Label SortName Control}
    (steps : ∀ {direction other label sorts before after},
      Local.ObservedStep observe direction other label sorts before after ↔ transition direction other label sorts before after)
    (run : ProductExec) (role : Fin n)
    (fair : run.Fair)
    (live : run.Live Configuration.queues (Configuration.waitingWith transition))
    (ready : ∀ index, ∃ head, observe ((run.states index).endpoints role) head)
    (peers : ∀ {index direction other first rest},
      observe ((run.states index).endpoints role) (.choice direction other first rest) → role ≠ other) (start : Nat) :
    Local.Async.Follows observe ((run.states start).endpoints role) (endpointPath run role start) := by
  apply endpointPath_follows_with (fun moved => steps.mpr moved) run role ?_ start
  intro index ended
  obtain ⟨head, exposed⟩ := ready index
  cases head with
  | «end» => exact exposed
  | choice direction other first rest =>
    have observedStep : Local.ObservedStep observe direction other first.label first.sorts
        ((run.states index).endpoints role) first.next :=
      ⟨_, exposed, .choose (by cases first; exact List.mem_cons_self)⟩
    have action := steps.mp observedStep
    have distinct := peers exposed
    exfalso
    cases direction with
    | send =>
      let event : Fifo := ⟨.send, ⟨role, other, distinct⟩, (first.label, first.sorts)⟩
      obtain ⟨after, enabled⟩ :=
        Configuration.enabled_of_endpoint_step_with (event := event) action (fun impossible => nomatch impossible)
      exact no_enabled_of_endpointPath_ended fair ended (Nat.le_refl index) (event := event) rfl enabled
    | receive =>
      let channel : Cfsm.Channel n := ⟨other, role, Ne.symm distinct⟩
      obtain ⟨j, later, message, served⟩ := live.2 index channel ⟨_, _, _, action⟩
      exact no_enabled_of_endpointPath_ended fair ended later
        (event := ⟨.receive, channel, message⟩) rfl (Cfsm.Execution.event_step served)

/-- The projection of a live fair run is maximal at every participant.
Fairness excludes an exposed send once the role stops, and liveness
excludes an exposed receive. -/
theorem endpointPath_follows_of_live (run : Exec) (role : Fin n)
    (fair : run.Fair)
    (live : run.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender))
    (ready : ∀ index, ∃ head, Local.observes ((run.states index).endpoints role) head)
    (peers : ∀ index, Global.peersDistinct role ((run.states index).endpoints role)) (start : Nat) :
    Local.Async.Follows Local.observes ((run.states start).endpoints role) (endpointPath run role start) := by
  refine endpointPath_follows_of_live_with Local.observes_step_iff run role fair live ready ?_ start
  intro index direction other first rest exposed
  have observed : Local.ObservedStep Local.observes direction other first.label first.sorts
      ((run.states index).endpoints role) first.next :=
    ⟨_, exposed, .choose (by cases first; exact List.mem_cons_self)⟩
  exact (Global.peersDistinct_step (peers index) (Local.observes_step_iff.mp observed)).1

/-- A single-input or single-output pruning can retain an execution of
any observed control, including varying choices on recursive visits. -/
theorem exists_pruning_of_execution_with
    {observe : Local.Observe (Fin n) Label SortName Control}
    (functional : observe.Functional)
    (observed : ∀ {direction other label sorts before after}, transition direction other label sorts before after →
      Local.ObservedStep observe direction other label sorts before after)
    (run : ProductExec) (role : Fin n) (resolve : Direction) (start : Nat)
    {invariant : Control → Prop}
    (progress : ∀ state, invariant state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    (valid : invariant ((run.states start).endpoints role)) :
    ∃ tree path, Local.Async.Prunes resolve observe ((run.states start).endpoints role) tree ∧
      Local.Async.Follows Local.Async.Tree.observes tree path ∧ path.Extends (endpointPath run role start) := by
  have scheduled (i : Nat) (action : Act) (j : Nat)
      (selected : run.advanceProjection (fun event => event.subject = role) endpointAction i = some (action, j)) :
      Local.ObservedStep observe action.direction action.peer action.label action.sorts
        ((run.states i).endpoints role) ((run.states j).endpoints role) := by
    obtain ⟨⟨index, event⟩, dispatched, same⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact observed (endpointPath_step_with dispatched).2.1
  exact Local.Async.Prunes.exists_following_schedule functional progress resolve
    (fun i => (run.states i).endpoints role) (run.advanceProjection (fun event => event.subject = role) endpointAction) scheduled start valid

/-- A single-input or single-output pruning can retain a participant's
entire FIFO execution, including varying choices on recursive visits. -/
theorem exists_pruning_of_execution [DecidableEq Label] (run : Exec) (role : Fin n) (resolve : Direction)
    (start : Nat) (guarded : ((run.states start).endpoints role).guarded)
    (distinct : ((run.states start).endpoints role).distinctLabels) :
    ∃ tree path, Local.Async.Prunes resolve Local.observes ((run.states start).endpoints role) tree ∧
      Local.Async.Follows Local.Async.Tree.observes tree path ∧ path.Extends (endpointPath run role start) := by
  obtain ⟨invariant, valid, guards⟩ := Local.validated_observations guarded distinct
  have progress : ∀ state, invariant state →
      ∃ head, Local.observes state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next := by
    intro state active
    obtain ⟨head, visible, _, ready⟩ := guards state active
    exact ⟨head, visible, ready⟩
  exact exists_pruning_of_execution_with Local.observes_functional
    (fun moved => Local.observes_step_iff.mpr moved) run role resolve start progress valid

end Mpst.Scoped.Async
