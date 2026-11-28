import Mpst.Process.Typing

namespace Mpst.Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

def Message.erase (message : Message Label Value) : Label × List SortName :=
  (message.label, message.sorts)

abbrev Event (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) :=
  Cfsm.Event n (Message Label Value)

def Event.erase (event : Event n Label Value) : Scoped.Async.FifoEvent n Label SortName :=
  ⟨event.direction, event.channel, event.message.erase⟩

abbrev Programs (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) :=
  Fin n → Proc (Fin n) Label Value 0

/-- A fixed session is a parallel product of one process per role, with a
directed FIFO queue for each pair of distinct roles. -/
structure Configuration (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) where
  programs : Programs n Label Value
  queues : Cfsm.Queues n (Message Label Value)

def Configuration.initial (programs : Programs n Label Value) : Configuration n Label Value :=
  ⟨programs, Cfsm.emptyQueues⟩

def Configuration.step (event : Event n Label Value)
    (before after : Configuration n Label Value) : Prop :=
  Step (Scoped.Async.peer event.erase) event.message event.direction
      (before.programs event.subject) (after.programs event.subject) ∧
    (∀ role, role ≠ event.subject → after.programs role = before.programs role) ∧
    Cfsm.QueueStep event before.queues after.queues

/-- Queue compatibility is equality after erasing values channel by channel. -/
def Configuration.Implements (processes : Configuration n Label Value)
    (types : Scoped.Async.Configuration n Label SortName) : Prop :=
  (∀ role, Typed (processes.programs role) (types.endpoints role)) ∧
    ∀ channel, (processes.queues channel).map Message.erase = types.queues channel

theorem Configuration.initial_implements {programs : Programs n Label Value}
    {endpoints : Scoped.Async.Endpoints n Label SortName}
    (typed : ∀ role, Typed (programs role) (endpoints role)) :
    (initial programs).Implements (Scoped.Async.Configuration.initial endpoints) :=
  ⟨typed, fun _ => rfl⟩

private theorem erase_queue_step {event : Event n Label Value}
    {before after : Cfsm.Queues n (Message Label Value)}
    (move : Cfsm.QueueStep event before after) :
    Cfsm.QueueStep event.erase (fun channel => (before channel).map Message.erase)
      (fun channel => (after channel).map Message.erase) := by
  refine ⟨?_, fun channel distinct => congrArg (List.map Message.erase) (move.2 channel distinct)⟩
  have active := move.1
  cases direction : event.direction <;>
    simp only [direction] at active <;>
    simpa [Event.erase, direction] using congrArg (List.map Message.erase) active

/-- One process step preserves the network typing and simulates a local FIFO
step, including the erased contents of all message queues. -/
theorem Configuration.step_preservation {event : Event n Label Value}
    {before after : Configuration n Label Value} {types : Scoped.Async.Configuration n Label SortName}
    (move : step event before after) (typed : before.Implements types) :
    ∃ residual, Scoped.Async.Configuration.step event.erase types residual ∧ after.Implements residual := by
  obtain ⟨nextType, localMove, nextTyped⟩ := move.1.preservation (typed.1 event.subject)
  let next : Scoped.Async.Endpoints n Label SortName :=
    fun role => if role = event.subject then nextType else types.endpoints role
  let residual : Scoped.Async.Configuration n Label SortName :=
    ⟨next, fun channel => (after.queues channel).map Message.erase⟩
  refine ⟨residual, ⟨?_, ?_, ?_⟩, ⟨?_, fun _ => rfl⟩⟩
  · simpa [Scoped.Async.EndpointStep, residual, next, Event.erase, Message.erase, Cfsm.Event.subject]
      using localMove
  · intro role different
    change role ≠ event.subject at different
    simp [residual, next, different]
  · have queues := erase_queue_step move.2.2
    have same : (fun channel => (before.queues channel).map Message.erase) = types.queues :=
      funext typed.2
    rw [same] at queues
    exact queues
  · intro role
    by_cases active : role = event.subject
    · subst role
      simpa [residual, next] using nextTyped
    · simpa [residual, next, active, move.2.1 role active] using typed.1 role

theorem Configuration.run_preservation {trace : List (Event n Label Value)}
    {before after : Configuration n Label Value} {types : Scoped.Async.Configuration n Label SortName}
    (run : Run step trace before after) (typed : before.Implements types) :
    ∃ residual, Run Scoped.Async.Configuration.step (trace.map Event.erase) types residual ∧
      after.Implements residual := by
  induction run generalizing types with
  | empty => exact ⟨_, .empty, typed⟩
  | cons move _ ih =>
    obtain ⟨middle, localMove, middleTyped⟩ := step_preservation move typed
    obtain ⟨_, localRun, residualTyped⟩ := ih middleTyped
    exact ⟨_, .cons localMove localRun, residualTyped⟩

end Mpst.Process
