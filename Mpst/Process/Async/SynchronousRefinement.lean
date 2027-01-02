import Mpst.Process.Async.Safety
import Mpst.Theory.Fifo.Simulation

namespace Mpst.Process.Async

open Mpst.Scoped (Local)

variable {n : Nat} {Label SortName : Type}

local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName
local notation "TypeStep" => Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)

private def Coupled (actual expected : Types) : Prop :=
  TypeLive expected ∧ actual.queues = expected.queues ∧
    ∀ role, Sync.Refines (actual.endpoints role) (expected.endpoints role)

private theorem Coupled.advances {actual expected residual : Types} {event : Fifo}
    (related : Coupled actual expected) (move : TypeStep event actual residual) :
    ∃ next, TypeStep event expected next ∧ Coupled residual next := by
  obtain ⟨live, queues, types⟩ := related
  have sameAction : ∃ after, Scoped.Async.EndpointStep event (expected.endpoints event.subject) after ∧
      Sync.Refines (residual.endpoints event.subject) after := by
    obtain ⟨direction, channel, label, sorts⟩ := event
    cases direction with
    | send => exact (types channel.sender).send move.1
    | receive =>
      have queued : actual.queues channel = (label, sorts) :: residual.queues channel := move.2.2.1
      have waits : TypeWaitsFor expected channel :=
        (types channel.receiver).ready.mp ⟨label, sorts, _, move.1⟩
      exact (types channel.receiver).match_receive move.1 (live.receive_compatible (queues ▸ queued) waits)
  obtain ⟨after, step, keeps⟩ := sameAction
  let endpoints role := if role = event.subject then after else expected.endpoints role
  let next : Types := ⟨endpoints, residual.queues⟩
  have advances : TypeStep event expected next := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [next, endpoints] using step
    · intro role inactive
      simp [next, endpoints, inactive]
    · exact queues ▸ move.2.2
  refine ⟨next, advances, live.after_run (.cons advances .empty), rfl, ?_⟩
  intro role
  by_cases active : role = event.subject
  · subst role
    simpa [next, endpoints] using keeps
  · simpa [next, endpoints, active, move.2.1 role active] using types role

private theorem Coupled.canServe {actual expected after : Types} {event : Fifo}
    (related : Coupled actual expected) (step : TypeStep event expected after) :
    ∃ action next, TypeStep action actual next ∧ action.Serves event := by
  obtain ⟨_, queues, endpoints⟩ := related
  obtain ⟨direction, channel, label, sorts⟩ := event
  cases direction with
  | send =>
    obtain ⟨otherLabel, otherSorts, _, localMove⟩ :=
      (endpoints channel.sender).ready.mpr ⟨label, sorts, _, step.1⟩
    let actualEvent : Fifo := ⟨.send, channel, (otherLabel, otherSorts)⟩
    obtain ⟨next, advanced⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step
      (event := actualEvent) localMove (fun impossible => nomatch impossible)
    exact ⟨actualEvent, next, advanced, rfl, rfl, fun impossible => nomatch impossible⟩
  | receive =>
    obtain ⟨_, localMove, _⟩ := (endpoints channel.receiver).receive step.1
    have queued : expected.queues channel = (label, sorts) :: after.queues channel := step.2.2.1
    let actualEvent : Fifo := ⟨.receive, channel, (label, sorts)⟩
    obtain ⟨next, advanced⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step
      (event := actualEvent) localMove (fun _ => ⟨after.queues channel, queues.symm ▸ queued⟩)
    exact ⟨actualEvent, next, advanced, rfl, rfl, fun _ => rfl⟩

/-- Synchronous refinements preserve liveness even when sends and receives
are executed separately through FIFO buffers. This also supports a
characteristic context built from a selected input subtree. -/
theorem TypeLive.of_sync_refines {actual expected : Types} (live : TypeLive expected)
    (queues : actual.queues = expected.queues)
    (related : ∀ role, Sync.Refines (actual.endpoints role) (expected.endpoints role)) : TypeLive actual := by
  intro run begins fair
  have coupled : Coupled (run.states 0) expected := begins.symm ▸ (show Coupled actual expected from
    ⟨live, queues, related⟩)
  obtain ⟨lifted, starts, events, states⟩ :=
    run.simulate id Coupled (fun move coupling => coupling.advances move)
      (fun coupling move => by
        obtain ⟨event, next, step, _⟩ := coupling.canServe move
        exact ⟨event, next, step⟩) coupled
  have liftedFair := fair.simulate events states (fun coupling step => coupling.canServe step) (fun serves => serves)
  have progresses := live lifted starts liftedFair
  have parallel (index : Nat) : lifted.events index = run.events index := by simpa using events index
  constructor
  · intro i channel message rest queued
    have same := congrFun (states i).2.1 channel
    obtain ⟨j, later, fired⟩ := progresses.1 i channel message rest (same ▸ queued)
    exact ⟨j, later, parallel j ▸ fired⟩
  · intro i channel waiting
    have same := ((states i).2.2 channel.receiver).ready.mp waiting
    obtain ⟨j, later, message, fired⟩ := progresses.2 i channel same
    exact ⟨j, later, message, parallel j ▸ fired⟩

theorem preservesTypeLive_of_syncSubtype [DecidableEq Label] {hole : Fin n}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (subtype : Local.SyncSubtype candidate expected) (guarded : candidate.guarded)
    (distinct : candidate.distinctLabels) : PreservesTypeLive hole candidate expected := by
  intro types atHole _ _ live
  apply live.of_sync_refines (actual := replaceEndpoint types hole candidate) rfl
  intro role
  by_cases atRole : role = hole
  · subst role
    simp [replaceEndpoint, atHole]
    exact .inr ⟨subtype, Local.Unambiguous.of_validated guarded distinct⟩
  · simp [replaceEndpoint, atRole]
    exact .inl rfl

end Mpst.Process.Async
