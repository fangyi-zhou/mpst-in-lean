import Mpst.Scoped.Async.Projection.HalfSoundness
import Mpst.Scoped.Async.Projection.Completeness

namespace Mpst.Scoped.Async

open Mpst.Scoped.Local (Head)

variable {n : Nat} {Label SortName StateType : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "E" => Event (Fin n) Label SortName

private theorem global_step_of_compatible_head {event : E} {before : G}
    {related : G → StateType → Prop} {head : Head (Fin n) Label SortName StateType} {next : StateType}
    {messages : List (Label × List SortName)}
    (compatible : CompatibleHead event.subject related before head)
    (move : Head.Step event.direction (peer event.toCfsm) event.communication.label event.communication.payloads head next)
    (queues : ChannelProjection event.toCfsm.channel before messages)
    (receivable : Receivable event messages) :
    ∃ after, Step event before after := by
  induction compatible generalizing messages with
  | absent => cases move
  | unfold _ ih =>
    cases queues with
    | mu original =>
      have unrolled := initial_unfold original ▸ initial_projects_channel event.toCfsm.channel original.unfold
      obtain ⟨_, moved⟩ := ih move unrolled receivable
      exact ⟨_, .unfold moved⟩
  | visible visibility menu =>
    obtain ⟨direction, other⟩ := menu.step_action move
    cases visibility with
    | readySend actor =>
      have same := send_channel direction actor other
      cases event with
      | mk dir message =>
        cases direction
        obtain ⟨_, reflected, _⟩ := menu.reflect_send move
        rw [other] at reflected
        cases reflected with
        | choose present =>
          obtain ⟨_, chosen⟩ := At.exists_of_choice present
          rw [← same]
          exact ⟨_, Step.send_at chosen⟩
    | readyReceive actor =>
      exact (ready_receive_blocked direction (receive_channel direction actor other) queues receivable).elim
    | pendingReceive actor =>
      exact pending_receive_of_fifo direction (receive_channel direction actor other) queues receivable
  | readyHidden sender receiver _ ih =>
    obtain ⟨_, movedFirst⟩ := ih .here move (ready_choice_projects_at queues .here) receivable
    obtain ⟨_, movedRest⟩ := StepAll.of_choices (fun atBranch =>
      ih (.there atBranch) move (ready_choice_projects_at queues (.there atBranch)) receivable)
    exact ⟨_, .underReady sender receiver movedFirst movedRest⟩
  | pendingHidden different selected _ ih =>
    obtain ⟨_, inside, allowed⟩ := pending_choice_projects_at different selected queues receivable
    obtain ⟨_, moved⟩ := ih move inside allowed
    exact Step.under_pending_at different selected moved

/-- Every local FIFO step is globally enabled under half-merge compatibility.
The queue head justifies a receive through every branch of a hidden choice. -/
theorem half_local_step_enabled {event : E} {before : G} {source next : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration before source) (moved : Configuration.step event.toCfsm source next) :
    ∃ after, Step event before after := by
  obtain ⟨_, observed, _, covered⟩ := (aligned.1 event.subject).heads
  obtain ⟨_, other, localStep⟩ := Local.observes_step_iff.mpr moved.1
  obtain rfl := Local.observes_functional observed other
  exact global_step_of_compatible_head covered localStep (aligned.2 _) moved.receivable

/-- A local FIFO step under full-merge compatibility is matched by a
global step whose residual is compatible with the given local residual. -/
theorem half_local_step_to_global {event : E} {before : G} {source next : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration before source) (moved : Configuration.step event.toCfsm source next) :
    ∃ after, Step event before after ∧ HalfProjectsConfiguration after next := by
  obtain ⟨after, step⟩ := half_local_step_enabled aligned moved
  obtain ⟨_, simulated, compatible⟩ := half_global_step_to_local aligned step
  have same := Configuration.step_unique_of (event := event.toCfsm) (source := source) (fun first second =>
    (aligned.1 event.subject).deterministic Local.observes_functional
      (Local.observes_step_iff.mpr first) (Local.observes_step_iff.mpr second)) simulated moved
  exact ⟨after, step, same ▸ compatible⟩

theorem half_local_run_to_global {trace : List (FifoEvent n Label SortName)}
    {global : G} {source next : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration global source) (run : Run Configuration.step trace source next) :
    ∃ after, Run Step (trace.map Event.ofCfsm) global after ∧ HalfProjectsConfiguration after next := by
  induction run generalizing global with
  | empty => exact ⟨global, .empty, aligned⟩
  | cons moved _ ih =>
    obtain ⟨middle, head, compatible⟩ :=
      half_local_step_to_global (event := Event.ofCfsm _) aligned (by simpa using moved)
    obtain ⟨after, rest, residual⟩ := ih compatible
    exact ⟨after, .cons head rest, residual⟩

/-- Full-merge compatibility preserves and reflects every finite FIFO prefix. -/
theorem half_global_local_traces_iff {global : G} {source : Configuration n Label SortName} {trace : List E}
    (aligned : HalfProjectsConfiguration global source) :
    (∃ after, Run Step trace global after) ↔ Configuration.traces source (trace.map Event.toCfsm) := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨next, moved, _⟩ := half_global_run_to_local aligned run
    exact ⟨next, moved⟩
  · rintro ⟨_, run⟩
    obtain ⟨after, moved, _⟩ := half_local_run_to_global aligned run
    exact ⟨after, by simpa [List.map_map, Function.comp_def] using moved⟩

end Mpst.Scoped.Async
