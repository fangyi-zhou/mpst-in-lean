import Mpst.Process.Async.Execution
import Mpst.Process.Core.ExecutionPath
import Mpst.Scoped.Async.Execution.Liveness

namespace Mpst.Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "ProcStep" => Configuration.step (n := n) (Label := Label) (Value := Value)
local notation "TypeStep" => Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)
local notation "A" => Scoped.Local.Async.Action (Fin n) Label SortName

/-- The local path of an erased execution is an actual path of its
program when the typed path is maximal. -/
theorem Configuration.erased_endpoint_executesPath {run : Cfsm.Execution ProcStep} {erased : Cfsm.Execution TypeStep}
    (events : ∀ time, erased.events time = (run.events time).map Event.erase)
    (typed : ∀ time, (run.states time).Implements (erased.states time))
    (role : Fin n) (ready : Scoped.Local.Unambiguous ((erased.states 0).endpoints role))
    (maximal : Scoped.Local.Async.Follows Scoped.Local.observes
      ((erased.states 0).endpoints role) (Scoped.Async.endpointPath erased role 0)) (start : Nat) :
    ExecutesPath ((run.states start).programs role) (Scoped.Async.endpointPath erased role start) := by
  let related (program : Proc (Fin n) Label Value 0) (path : Scoped.Local.Async.Path A) :=
    ∃ time, program = (run.states time).programs role ∧ path = Scoped.Async.endpointPath erased role time
  apply ExecutesPath.coinduct related ?_ _ _ ⟨start, rfl, rfl⟩
  rintro _ _ ⟨time, rfl, rfl⟩
  cases selected : erased.nextSelected (fun event => event.subject = role) time with
  | none =>
    have ended := Scoped.Async.endpointPath_ended_iff.mpr selected
    have follows := Scoped.Async.endpointPath_follows_at_cut erased role time ready maximal
    rcases (Scoped.Local.Async.Follows.eq_1 _ _ _).mp follows with ⟨_, ⟨head, exposed, view⟩⟩ |
      ⟨action, _, atHead, _, _⟩
    · have typeEnded : Scoped.Local.Exposes ((erased.states time).endpoints role) .end := by
        cases head <;> first | exact exposed | cases view
      exact .inl ⟨ended, ((typed time).1 role).terminates typeEnded⟩
    · rw [ended] at atHead
      cases atHead
  | some found =>
    obtain ⟨index, event⟩ := found
    obtain ⟨bounded, fired, active, first⟩ := Cfsm.Execution.nextSelected_spec selected
    obtain ⟨head, _, tail⟩ := Scoped.Async.endpointPath_step selected
    obtain ⟨actual, emitted, rfl⟩ := Option.map_eq_some_iff.mp ((events index).symm.trans fired)
    have stays : (run.states index).programs role = (run.states time).programs role := by
      apply Cfsm.Execution.component_eq_of_idle (run := run) (fun state => state.programs role)
        (fun event => event.subject = role) (fun moved outside => moved.2.1 role (Ne.symm outside)) bounded
      intro earlier starts precedes other fires belongs
      have maps : erased.events earlier = some (Event.erase other) := by simp [events, fires]
      exact first earlier starts precedes (Event.erase other) maps belongs
    have step := (Cfsm.Execution.event_step emitted).1
    change actual.subject = role at active
    rw [active, stays] at step
    exact .inr ⟨(actual.direction, Scoped.Async.peer actual.erase, actual.message), _, head, step, index + 1, rfl, tail⟩

end Mpst.Process
