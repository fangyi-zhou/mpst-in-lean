import Mpst.Core.Communication
import Mpst.Core.Trace

namespace Mpst.Cfsm

variable {n : Nat} {Message : Type}

structure Channel (n : Nat) where
  sender : Fin n
  receiver : Fin n
  distinct : sender ≠ receiver
  deriving DecidableEq

structure Event (n : Nat) (Message : Type) where
  direction : Direction
  channel : Channel n
  message : Message
  deriving DecidableEq

def Event.subject (event : Event n Message) : Fin n :=
  match event.direction with
  | .send => event.channel.sender
  | .receive => event.channel.receiver

def Event.dual (event : Event n Message) : Event n Message :=
  { event with direction :=
      match event.direction with
      | .send => .receive
      | .receive => .send }

@[simp] theorem Event.dual_dual (event : Event n Message) : event.dual.dual = event := by
  cases event with
  | mk direction channel message => cases direction <;> rfl

/-- A finite automaton whose edges belong to the given participant. The
alphabet consists of the messages used by its edges. -/
structure Machine (n : Nat) (Message : Type) (owner : Fin n) where
  size : Nat
  start : Fin size
  edges : List (Fin size × Event n Message × Fin size)
  owned : ∀ edge ∈ edges, edge.2.1.subject = owner

abbrev Network (n : Nat) (Message : Type) := (owner : Fin n) → Machine n Message owner

def Machine.Step {owner : Fin n} (machine : Machine n Message owner)
    (event : Event n Message) (before after : Fin machine.size) : Prop :=
  (before, event, after) ∈ machine.edges

abbrev Controls (system : Network n Message) := (owner : Fin n) → Fin (system owner).size

abbrev Queues (n : Nat) (Message : Type) := Channel n → List Message

structure Configuration (system : Network n Message) where
  controls : Controls system
  queues : Queues n Message

def emptyQueues : Queues n Message := fun _ => []

def initial (system : Network n Message) : Configuration system :=
  ⟨fun p => (system p).start, emptyQueues⟩

/-- The unbuffered transition system of the asynchronous product. One machine
changes its control state. This relation imposes no queue conditions. -/
def ControlStep {system : Network n Message} (event : Event n Message)
    (before after : Controls system) : Prop :=
  (system event.subject).Step event (before event.subject) (after event.subject) ∧
    ∀ p, p ≠ event.subject → after p = before p

/-- A send appends to its channel. A receive removes a matching head. -/
def QueueStep (event : Event n Message) (before after : Queues n Message) : Prop :=
  (match event.direction with
    | .send => after event.channel = before event.channel ++ [event.message]
    | .receive => before event.channel = event.message :: after event.channel) ∧
  ∀ channel, channel ≠ event.channel → after channel = before channel

theorem QueueStep.unique {event : Event n Message} {before left right : Queues n Message}
    (first : QueueStep event before left) (second : QueueStep event before right) : left = right := by
  funext channel
  by_cases same : channel = event.channel
  · subst channel
    cases direction : event.direction with
    | send =>
      have firstQueue : left event.channel = before event.channel ++ [event.message] := by
        simpa only [direction] using first.1
      have secondQueue : right event.channel = before event.channel ++ [event.message] := by
        simpa only [direction] using second.1
      exact firstQueue.trans secondQueue.symm
    | receive =>
      have firstQueue : before event.channel = event.message :: left event.channel := by
        simpa only [direction] using first.1
      have secondQueue : before event.channel = event.message :: right event.channel := by
        simpa only [direction] using second.1
      exact (List.cons.inj (firstQueue.symm.trans secondQueue)).2
  · exact (first.2 channel same).trans (second.2 channel same).symm

def Step {system : Network n Message} (event : Event n Message)
    (before after : Configuration system) : Prop :=
  ControlStep event before.controls after.controls ∧ QueueStep event before.queues after.queues

def Stable {system : Network n Message} (state : Configuration system) : Prop :=
  ∀ channel, state.queues channel = []

def Bounded {system : Network n Message} (capacity : Nat)
    (state : Configuration system) : Prop :=
  ∀ channel, (state.queues channel).length ≤ capacity

def BoundedStep {system : Network n Message} (capacity : Nat) (event : Event n Message)
    (before after : Configuration system) : Prop :=
  Step event before after ∧ Bounded capacity before ∧ Bounded capacity after

/-- A stable state reached by an execution that never exceeds one message per channel. -/
def OneBoundedStable {system : Network n Message} (state : Configuration system) : Prop :=
  Stable state ∧ ∃ actions, Run (BoundedStep 1) actions (initial system) state

private def oneMessage (channel : Channel n) (message : Message) : Queues n Message :=
  fun other => if other = channel then [message] else []

/-- A matching send and receive from empty queues can run asynchronously with
one message in flight and leave the queues empty again. -/
theorem control_pair_is_one_bounded {system : Network n Message}
    (channel : Channel n) (message : Message) {before middle after : Controls system}
    (send : ControlStep ⟨.send, channel, message⟩ before middle)
    (recv : ControlStep ⟨.receive, channel, message⟩ middle after) :
    Run (BoundedStep 1) [⟨.send, channel, message⟩, ⟨.receive, channel, message⟩]
      ⟨before, emptyQueues⟩ ⟨after, emptyQueues⟩ := by
  let between : Configuration system := ⟨middle, oneMessage channel message⟩
  have bounded : Bounded 1 between := by
    intro other
    by_cases eq : other = channel <;> simp [between, oneMessage, eq]
  have emptyBound (controls : Controls system) : Bounded 1 ⟨controls, emptyQueues⟩ := by
    intro other
    simp [emptyQueues]
  apply Run.cons (middle := between)
  · refine ⟨⟨send, ?_⟩, emptyBound before, bounded⟩
    exact ⟨by simp [between, oneMessage, emptyQueues],
      fun other different => by simp [between, oneMessage, emptyQueues, different]⟩
  · refine .cons ?_ .empty
    refine ⟨⟨recv, ?_⟩, bounded, emptyBound after⟩
    exact ⟨by simp [between, oneMessage, emptyQueues],
      fun other different => by simp [between, oneMessage, emptyQueues, different]⟩

end Mpst.Cfsm
