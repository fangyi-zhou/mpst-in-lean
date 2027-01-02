import Mpst.Process.Sync.Safety
import Mpst.Scoped.Async.Rendezvous
import Mpst.Scoped.Async.Projection.HalfCompleteness
import Mpst.Scoped.Async.Projection.FullInitial

namespace Mpst.Process.Sync

open Scoped.Async (Endpoints HalfProjectsConfiguration)

variable {n : Nat} {Label SortName : Type}

local notation "Ts" => Endpoints n Label SortName
local notation "Cfg" => Scoped.Async.Configuration n Label SortName
local notation "G" => Scoped.Global (Fin n) Label SortName 0

def TypeAction.communication (action : TypeAction n Label SortName) :
    Communication (Fin n) Label SortName :=
  ⟨action.1.sender, action.1.receiver, action.1.distinct, action.2.1, action.2.2⟩

/-- From empty queues, a type rendezvous can be executed by a send followed
immediately by its matching receive. The queues are empty again afterward. -/
theorem typeStep.to_fifo_pair {action : TypeAction n Label SortName} {before after : Ts}
    (move : typeStep action before after) :
    ∃ middle : Cfg,
      Scoped.Async.Configuration.step (Scoped.Async.Event.toCfsm ⟨.send, action.communication⟩) (.initial before) middle ∧
      Scoped.Async.Configuration.step (Scoped.Async.Event.toCfsm ⟨.receive, action.communication⟩) middle (.initial after) := by
  let endpoints : Ts := fun role => if role = action.1.sender then after role else before role
  let queued : Cfsm.Queues n (Label × List SortName) :=
    fun channel => if channel = action.1 then [action.2] else []
  refine ⟨⟨endpoints, queued⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change Scoped.Local.Step .send action.1.receiver action.2.1 action.2.2
      (before action.1.sender) (endpoints action.1.sender)
    simpa [endpoints] using move.send
  · intro role idle
    change role ≠ action.1.sender at idle
    change endpoints role = before role
    simp [endpoints, idle]
  · refine ⟨?_, ?_⟩
    · change queued action.1 = [] ++ [action.2]
      simp [queued]
    · intro channel idle
      change channel ≠ action.1 at idle
      change queued channel = []
      simp [queued, idle]
  · change Scoped.Local.Step .receive action.1.sender action.2.1 action.2.2
      (endpoints action.1.receiver) (after action.1.receiver)
    simpa [endpoints, action.1.distinct.symm] using move.receive
  · intro role idle
    change role ≠ action.1.receiver at idle
    change after role = endpoints role
    by_cases sender : role = action.1.sender
    · simp [endpoints, sender]
    · exact (move.idle role sender idle).trans (by simp [endpoints, sender])
  · refine ⟨?_, ?_⟩
    · change queued action.1 = [action.2]
      simp [queued]
    · intro channel idle
      change channel ≠ action.1 at idle
      change [] = queued channel
      simp [queued, idle]

theorem typeStep.of_fifo_pair {action : TypeAction n Label SortName} {before middle after : Cfg}
    (send : Scoped.Async.Configuration.step (Scoped.Async.Event.toCfsm ⟨.send, action.communication⟩) before middle)
    (receive : Scoped.Async.Configuration.step (Scoped.Async.Event.toCfsm ⟨.receive, action.communication⟩) middle after) :
    typeStep action before.endpoints after.endpoints := by
  have sender := receive.2.1 action.1.sender action.1.distinct
  have receiver := send.2.1 action.1.receiver action.1.distinct.symm
  exact ⟨sender.symm ▸ send.1, receiver ▸ receive.1,
    fun role differentSender differentReceiver =>
      (receive.2.1 role differentReceiver).trans (send.2.1 role differentSender)⟩

/-- Synchronous reductions of projected endpoints keep the asynchronous
projection invariant at the embedding of some synchronous global residual. -/
theorem typeStep.preserves_projection {action : TypeAction n Label SortName}
    {before after : Ts} {global : G} (move : typeStep action before after)
    (aligned : HalfProjectsConfiguration (Scoped.Async.initial global) (.initial before)) :
    ∃ residual : G, HalfProjectsConfiguration (Scoped.Async.initial residual) (.initial after) := by
  obtain ⟨_, send, receive⟩ := typeStep.to_fifo_pair move
  obtain ⟨_, _, middleAligned⟩ := Scoped.Async.half_local_step_to_global aligned send
  obtain ⟨_, _, finalAligned⟩ := Scoped.Async.half_local_step_to_global middleAligned receive
  obtain ⟨residual, rfl⟩ := Scoped.Async.initial_of_empty_queues _ finalAligned.2
  exact ⟨residual, finalAligned⟩

private theorem projected_progress {global : G} {types : Ts}
    (aligned : HalfProjectsConfiguration (Scoped.Async.initial global) (.initial types)) :
    TypeSuccessful types ∨ ∃ action after, typeStep action types after := by
  classical
  by_cases finished : TypeSuccessful types
  · exact .inl finished
  · obtain ⟨role, live⟩ := Classical.not_forall.mp finished
    obtain ⟨communication, _, _, send, receive⟩ :=
      Scoped.Async.exists_rendezvous_of_active aligned live
    obtain ⟨middle, sendMove, middleAligned⟩ := Scoped.Async.half_global_step_to_local aligned send
    obtain ⟨after, receiveMove, _⟩ := Scoped.Async.half_global_step_to_local middleAligned receive
    let action : TypeAction n Label SortName :=
      (⟨communication.sender, communication.receiver, communication.distinct⟩,
        communication.label, communication.payloads)
    exact .inr ⟨action, after.endpoints, typeStep.of_fifo_pair (action := action)
      (middle := middle) sendMove receiveMove⟩

/-- Full-merge projected endpoints make progress under synchronous rendezvous
and every send offered at a ready rendezvous is accepted. -/
theorem typeSafe_of_projection {global : G} {types : Ts}
    (aligned : HalfProjectsConfiguration (Scoped.Async.initial global) (.initial types)) :
    TypeSafe types := by
  intro trace after path
  induction path generalizing global with
  | empty =>
    refine ⟨?_, projected_progress aligned⟩
    rintro channel label sorts next send ⟨_, _, _, listen⟩
    exact Scoped.Async.projected_receiver_covers_send aligned channel send listen
  | cons moved _ ih =>
    obtain ⟨_, residual⟩ := typeStep.preserves_projection moved aligned
    exact ih residual

theorem typeSafe_of_projectFull [DecidableEq Label] [DecidableEq SortName]
    {global : G} {types : Ts} (projected : ∀ role, Scoped.Global.projectFull role global = some (types role)) :
    TypeSafe types :=
  typeSafe_of_projection (Scoped.Global.projectFull_initial_configuration projected)

end Mpst.Process.Sync
