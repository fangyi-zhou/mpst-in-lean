import Mpst.Scoped.Async.Semantics
import Mpst.Theory.Fifo.Product

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type} {depth target : Nat}

/-- The asynchronous transition of one local type. At this level each
transition consumes an action of exactly one endpoint. -/
inductive Step (direction : Direction) (peer : Role) (label : Label) (sorts : List SortName) :
    Local Role Label SortName depth → Local Role Label SortName depth → Prop where
  | selectHead : Step direction peer label sorts (.branch (direction, peer) label sorts next rest) next
  | selectTail :
      Branches.Selects label sorts next rest →
      Step direction peer label sorts (.branch (direction, peer) other payloads first rest) next
  | unfold : Step direction peer label sorts (Term.unfold body) next →
      Step direction peer label sorts (.mu body) next

theorem Step.substitute {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {before after : Local Role Label SortName depth} (move : Step direction peer label sorts before after)
    (sigma : Fin depth → Local Role Label SortName target) :
    Step direction peer label sorts (before.substitute sigma) (after.substitute sigma) := by
  induction move with
  | selectHead => exact .selectHead
  | selectTail selected => exact .selectTail (selected.substitute sigma)
  | unfold _ ih => exact .unfold (by rw [← Term.substitute_unfold]; exact ih)

end Mpst.Scoped.Local

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

abbrev FifoEvent (n : Nat) (Label SortName : Type) := Cfsm.Event n (Label × List SortName)

def Event.toCfsm (event : Event (Fin n) Label SortName) : FifoEvent n Label SortName :=
  let a := event.communication
  ⟨event.direction, ⟨a.sender, a.receiver, a.distinct⟩, (a.label, a.payloads)⟩

def Event.ofCfsm (event : FifoEvent n Label SortName) : Event (Fin n) Label SortName :=
  ⟨event.direction, ⟨event.channel.sender, event.channel.receiver, event.channel.distinct,
    event.message.1, event.message.2⟩⟩

@[simp] theorem Event.toCfsm_ofCfsm (event : FifoEvent n Label SortName) :
    (Event.ofCfsm event).toCfsm = event := by cases event; rfl

@[simp] theorem Event.ofCfsm_toCfsm (event : Event (Fin n) Label SortName) :
    Event.ofCfsm event.toCfsm = event := by cases event; rfl

@[simp] theorem Event.toCfsm_subject (event : Event (Fin n) Label SortName) :
    event.toCfsm.subject = event.subject := rfl

def peer (event : FifoEvent n Label SortName) : Fin n :=
  match event.direction with
  | .send => event.channel.receiver
  | .receive => event.channel.sender

abbrev Endpoint (n : Nat) (Label SortName : Type) := Scoped.Local (Fin n) Label SortName 0

def EndpointStep (event : FifoEvent n Label SortName)
    (before after : Endpoint n Label SortName) : Prop :=
  Local.Step event.direction (peer event) event.message.1 event.message.2 before after

abbrev Endpoints (n : Nat) (Label SortName : Type) := Fin n → Endpoint n Label SortName

/-- The transition of one local control, indexed by its local action. -/
abbrev EndpointTransition (n : Nat) (Label SortName Control : Type) :=
  Direction → Fin n → Label → List SortName → Control → Control → Prop

structure Configuration (n : Nat) (Label SortName : Type) (Control : Type := Endpoint n Label SortName) where
  endpoints : Fin n → Control
  queues : Cfsm.Queues n (Label × List SortName)

def Configuration.initial (endpoints : Endpoints n Label SortName) :
    Configuration n Label SortName :=
  ⟨endpoints, Cfsm.emptyQueues⟩

variable {Control : Type}
variable {transition : EndpointTransition n Label SortName Control}

abbrev EndpointTransition.onEvent (transition : EndpointTransition n Label SortName Control)
    (event : FifoEvent n Label SortName) : Control → Control → Prop :=
  transition event.direction (peer event) event.message.1 event.message.2

/-- All actions from a control share its direction and peer. -/
def EndpointTransition.SingleGuard (transition : EndpointTransition n Label SortName Control) : Prop :=
  ∀ {source left right firstDir secondDir firstPeer secondPeer firstLabel secondLabel firstSorts secondSorts},
    transition firstDir firstPeer firstLabel firstSorts source left →
    transition secondDir secondPeer secondLabel secondSorts source right → firstDir = secondDir ∧ firstPeer = secondPeer

/-- In a FIFO product, an event advances only its subject's local control. -/
def Configuration.stepWith (transition : EndpointTransition n Label SortName Control)
    (event : FifoEvent n Label SortName) (before after : Configuration n Label SortName Control) : Prop :=
  transition.onEvent event (before.endpoints event.subject) (after.endpoints event.subject) ∧
    (∀ role, role ≠ event.subject → after.endpoints role = before.endpoints role) ∧
    Cfsm.QueueStep event before.queues after.queues

/-- The receiving control is waiting for input from the channel's sender. -/
def Configuration.waitingWith (transition : EndpointTransition n Label SortName Control)
    (configuration : Configuration n Label SortName Control) (channel : Cfsm.Channel n) : Prop :=
  ∃ label sorts next, transition .receive channel.sender label sorts (configuration.endpoints channel.receiver) next

/-- Product scheduling depends only on a control's next direction and peer. -/
theorem Configuration.persistent_with
    (singlePeer : transition.SingleGuard) :
    Cfsm.Persistent (Configuration.stepWith transition) := by
  apply Cfsm.persistent_of_product Configuration.endpoints Configuration.queues
    transition.onEvent
    (fun endpoints queues => ⟨⟨endpoints, queues⟩, rfl, rfl⟩) (fun {_ _ _} => Iff.rfl)
  intro first second _ _ _ subject left right
  obtain ⟨direction, other⟩ := singlePeer left right
  exact Cfsm.Event.key_of_subject_peer direction subject other

theorem Configuration.receiveUnique_with :
    Cfsm.ReceiveUnique (Configuration.stepWith transition) :=
  Cfsm.receiveUnique_of_queueSteps Configuration.queues (fun move => move.2.2)

theorem Configuration.exists_fair_with (guard : transition.SingleGuard)
    (state : Configuration n Label SortName Control) :
    ∃ run : Cfsm.Execution (Configuration.stepWith transition), run.states 0 = state ∧ run.Fair :=
  Cfsm.exists_fair (Configuration.persistent_with (transition := transition) guard)
    Configuration.receiveUnique_with state

/-- Pairwise distinct scoped endpoints communicate through directed FIFO queues. -/
def Configuration.step (event : FifoEvent n Label SortName)
    (before after : Configuration n Label SortName) : Prop :=
  EndpointStep event (before.endpoints event.subject) (after.endpoints event.subject) ∧
    (∀ role, role ≠ event.subject → after.endpoints role = before.endpoints role) ∧
    Cfsm.QueueStep event before.queues after.queues

/-- Endpoint determinism and FIFO determinism determine the whole residual
configuration for a given event. -/
theorem Configuration.stepWith_unique_of {event : FifoEvent n Label SortName}
    {source first second : Configuration n Label SortName Control}
    (deterministic : ∀ {a b},
      transition.onEvent event (source.endpoints event.subject) a →
      transition.onEvent event (source.endpoints event.subject) b → a = b)
    (left : Configuration.stepWith transition event source first)
    (right : Configuration.stepWith transition event source second) :
    first = second := by
  obtain ⟨leftMove, leftIdle, leftQueue⟩ := left
  obtain ⟨rightMove, rightIdle, rightQueue⟩ := right
  have endpoints : first.endpoints = second.endpoints := by
    funext role
    by_cases active : role = event.subject
    · subst role
      exact deterministic leftMove rightMove
    · exact (leftIdle role active).trans (rightIdle role active).symm
  have queues := leftQueue.unique rightQueue
  cases first
  cases second
  congr

theorem Configuration.step_unique_of {event : FifoEvent n Label SortName}
    {source first second : Configuration n Label SortName}
    (deterministic : ∀ {a b}, EndpointStep event (source.endpoints event.subject) a →
      EndpointStep event (source.endpoints event.subject) b → a = b)
    (left : Configuration.step event source first) (right : Configuration.step event source second) :
    first = second :=
  Configuration.stepWith_unique_of deterministic left right

def Configuration.traces (initial : Configuration n Label SortName)
    (trace : List (FifoEvent n Label SortName)) : Prop :=
  ∃ after, Run Configuration.step trace initial after

end Mpst.Scoped.Async
