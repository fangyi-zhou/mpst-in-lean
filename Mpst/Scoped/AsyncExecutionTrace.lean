import Mpst.Scoped.AsyncPruningProperties
import Mpst.Scoped.AsyncPruningSchedule
import Mpst.Theory.FifoSelection
import Mpst.Scoped.CharacteristicGlobal

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Env" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "Fifo" => FifoEvent n Label SortName

/-- An endpoint action becomes enabled in the FIFO product when its queue
prerequisite holds. Sends have no queue prerequisite. -/
theorem Configuration.enabled_of_endpoint_step {state : Env} {event : Fifo} {next : Endpoint n Label SortName}
    (localMove : EndpointStep event (state.endpoints event.subject) next)
    (queued : event.direction = .receive → ∃ rest, state.queues event.channel = event.message :: rest) :
    ∃ residual, Configuration.step event state residual := by
  obtain ⟨buffers, advances⟩ := Cfsm.QueueStep.exists_of_enabled event state.queues queued
  let endpoints role := if role = event.subject then next else state.endpoints role
  refine ⟨⟨endpoints, buffers⟩, ?_, ?_, advances⟩
  · simpa [endpoints] using localMove
  · intro role idle
    simp [endpoints, idle]

private noncomputable def advanceEndpoint (run : Exec) (role : Fin n) (start : Nat) :
    Option (Act × Nat) :=
  (run.nextSelected (fun event => event.subject = role) start).map
    fun (index, event) => (endpointAction event, index + 1)

/-- The executed local actions of one participant, in the order in which
they occurred. The path ends if the participant takes no further steps,
even if it still has an exposed input. -/
noncomputable def endpointPath (run : Exec) (role : Fin n) (start : Nat) : Local.Async.Path Act :=
  Local.Async.Path.unfold (advanceEndpoint run role) start

private theorem endpoint_idle {run : Exec} {role : Fin n} {start stop : Nat}
    (bounded : start ≤ stop)
    (inactive : ∀ index, start ≤ index → index < stop →
      ∀ (event : Fifo), run.events index = some event → event.subject ≠ role) :
    (run.states stop).endpoints role = (run.states start).endpoints role := by
  have stays : ∀ offset, start + offset ≤ stop →
      (run.states (start + offset)).endpoints role = (run.states start).endpoints role := by
    intro offset
    induction offset with
    | zero => intro _; rfl
    | succ offset ih =>
      intro before
      have earlier : start + offset < stop := by omega
      have idle := ih (Nat.le_of_lt earlier)
      have dispatched := run.follows (start + offset)
      cases seen : run.events (start + offset) with
      | none =>
        simp only [Cfsm.ExecutionStep, seen] at dispatched
        exact dispatched.1 ▸ idle
      | some event =>
        simp only [Cfsm.ExecutionStep, seen] at dispatched
        exact (dispatched.2.1 role (Ne.symm (inactive _ (Nat.le_add_right _ _) earlier _ seen))).trans idle
  simpa only [Nat.add_sub_of_le bounded] using
    stays (stop - start) (by simpa only [Nat.add_sub_of_le bounded] using Nat.le_refl stop)

theorem endpointPath_step {run : Exec} {role : Fin n} {start index : Nat} {event : Fifo}
    (selected : run.nextSelected (fun event => event.subject = role) start = some (index, event)) :
    (endpointPath run role start).atIndex 0 = some (endpointAction event) ∧
      EndpointStep event ((run.states start).endpoints role) ((run.states (index + 1)).endpoints role) ∧
      (endpointPath run role start).tail = endpointPath run role (index + 1) := by
  have next := Cfsm.Execution.nextSelected_spec selected
  have idle := endpoint_idle next.1 next.2.2.2
  have advance : advanceEndpoint run role start = some (endpointAction event, index + 1) := by
    rw [advanceEndpoint, selected]
    rfl
  have step := (Cfsm.Execution.event_step next.2.1).1
  rw [next.2.2.1, idle] at step
  exact ⟨by simp [endpointPath, advance], step, Local.Async.Path.unfold_tail advance⟩

theorem endpointPath_ended_iff {run : Exec} {role : Fin n} {start : Nat} :
    (endpointPath run role start).atIndex 0 = none ↔
      run.nextSelected (fun event => event.subject = role) start = none := by
  rw [endpointPath, Local.Async.Path.unfold_head, advanceEndpoint]
  cases run.nextSelected (fun event => event.subject = role) start <;> simp

/-- A role with no future scheduled actions has no enabled step at any
subsequent state of a fair FIFO execution. -/
theorem no_enabled_of_endpointPath_ended {run : Exec} {role : Fin n} {start : Nat}
    (fair : run.Fair) (ended : (endpointPath run role start).atIndex 0 = none)
    {index : Nat} (later : start ≤ index) {event : Fifo} {after : Env}
    (owned : event.subject = role) : ¬ Configuration.step event (run.states index) after := by
  intro ready
  obtain ⟨j, delayed, dispatched, scheduled, direction, channel, _⟩ := fair index event after ready
  have same : dispatched.subject = role := by
    simpa only [Cfsm.Event.subject, direction, channel] using owned
  have absent := (Cfsm.Execution.nextSelected_none_iff run (fun e => e.subject = role) start).mp
    (endpointPath_ended_iff.mp ended)
  exact absent j (Nat.le_trans later delayed) dispatched scheduled same

/-- If a role actually terminates when its projected execution ends,
its executed actions form a maximal path of the local endpoint. -/
theorem endpointPath_follows (run : Exec) (role : Fin n)
    (terminates : ∀ start, (endpointPath run role start).atIndex 0 = none →
      Local.observes ((run.states start).endpoints role) .end) (start : Nat) :
    Local.Async.Follows Local.observes ((run.states start).endpoints role) (endpointPath run role start) := by
  let related := fun state path =>
    ∃ i, state = (run.states i).endpoints role ∧ path = endpointPath run role i
  apply Local.Async.Follows.coinduct Local.observes related ?_ _ _ ⟨start, rfl, rfl⟩
  rintro _ _ ⟨i, rfl, rfl⟩
  cases selected : run.nextSelected (fun e => e.subject = role) i with
  | none =>
    have ended := endpointPath_ended_iff.mpr selected
    exact .inl ⟨ended, terminates i ended⟩
  | some found =>
    obtain ⟨j, event⟩ := found
    obtain ⟨head, localMove, tail⟩ := endpointPath_step selected
    exact .inr ⟨endpointAction event, _, head, Local.observes_step_iff.mpr localMove,
      j + 1, rfl, tail⟩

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
  apply endpointPath_follows run role ?_ start
  intro index ended
  obtain ⟨head, exposed⟩ := ready index
  cases head with
  | «end» => exact exposed
  | choice direction other first rest =>
    have observedStep : Local.ObservedStep Local.observes direction other first.label first.sorts
        ((run.states index).endpoints role) first.next :=
      ⟨_, exposed, .choose (by cases first; exact List.mem_cons_self)⟩
    have action := Local.observes_step_iff.mp observedStep
    have distinct := (Global.peersDistinct_step (peers index) action).1
    exfalso
    cases direction with
    | send =>
      let event : Fifo := ⟨.send, ⟨role, other, distinct⟩, (first.label, first.sorts)⟩
      obtain ⟨after, enabled⟩ :=
        Configuration.enabled_of_endpoint_step (event := event) action (fun impossible => nomatch impossible)
      exact no_enabled_of_endpointPath_ended fair ended (Nat.le_refl index) (event := event) rfl enabled
    | receive =>
      let channel : Cfsm.Channel n := ⟨other, role, Ne.symm distinct⟩
      obtain ⟨j, later, message, served⟩ := live.2 index channel ⟨_, _, _, action⟩
      exact no_enabled_of_endpointPath_ended fair ended later
        (event := ⟨.receive, channel, message⟩) rfl (Cfsm.Execution.event_step served)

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
  have scheduled (i : Nat) (action : Act) (j : Nat)
      (selected : advanceEndpoint run role i = some (action, j)) :
      Local.ObservedStep Local.observes action.direction action.peer action.label action.sorts
        ((run.states i).endpoints role) ((run.states j).endpoints role) := by
    obtain ⟨⟨index, event⟩, dispatched, same⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact Local.observes_step_iff.mpr (endpointPath_step dispatched).2.1
  exact Local.Async.Prunes.exists_following_schedule Local.observes_functional progress resolve
    (fun i => (run.states i).endpoints role) (advanceEndpoint run role) scheduled start valid

end Mpst.Scoped.Async
