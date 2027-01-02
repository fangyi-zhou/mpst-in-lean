import Mpst.Process.Async.Preciseness.Definition
import Mpst.Theory.Fifo.Simulation

namespace Mpst.Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "TypeEvent" => Scoped.Async.FifoEvent n Label SortName
local notation "ProcEvent" => Event n Label Value
local notation "TypeStep" => Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)
local notation "ProcStep" => Configuration.step (n := n) (Label := Label) (Value := Value)

private theorem Configuration.move_of_local {network : Network} {event : ProcEvent}
    {program : Proc (Fin n) Label Value 0}
    (move : Step (Scoped.Async.peer event.erase) event.message event.direction
      (network.programs event.subject) program)
    (head : event.direction = .receive → ∃ rest, network.queues event.channel = event.message :: rest) :
    ∃ next, Configuration.step event network next := by
  obtain ⟨queues, advanced⟩ := Cfsm.QueueStep.exists_of_enabled event network.queues head
  let programs : Programs n Label Value :=
    fun role => if role = event.subject then program else network.programs role
  exact ⟨⟨programs, queues⟩, by simpa [programs] using move,
    fun role idle => by simp [programs, idle], advanced⟩

/-- A typed process network can serve any enabled type action. A committed
send can select a different branch on the same channel. A receive consumes
the concrete value at the head of the corresponding queue. -/
theorem Configuration.canServe {network : Network} {types residual : Types} {event : TypeEvent}
    (typed : network.Implements types) (enabled : Scoped.Async.Configuration.step event types residual) :
    ∃ performed : ProcEvent, ∃ next,
      Configuration.step performed network next ∧ performed.erase.Serves event := by
  obtain ⟨direction, channel, payload⟩ := event
  cases direction with
  | send =>
    have localStep := enabled.1
    change Scoped.Local.Step .send channel.receiver payload.1 payload.2
      (types.endpoints channel.sender) _ at localStep
    obtain ⟨message, _, send⟩ := (typed.1 channel.sender).send_ready localStep
    let action : ProcEvent := ⟨.send, channel, message⟩
    obtain ⟨next, move⟩ := Configuration.move_of_local (event := action) send (by intro impossible; cases impossible)
    exact ⟨action, next, move, rfl, rfl, by intro impossible; cases impossible⟩
  | receive =>
    have queued : types.queues channel = payload :: residual.queues channel := enabled.2.2.1
    obtain ⟨message, rest, concrete, erased, _⟩ :=
      List.map_eq_cons_iff.mp ((typed.2 channel).trans queued)
    have localStep := enabled.1
    change Scoped.Local.Step .receive channel.sender payload.1 payload.2
      (types.endpoints channel.receiver) _ at localStep
    rw [← erased] at localStep
    obtain ⟨_, receive, _⟩ := (typed.1 channel.receiver).receive_ready localStep
    let action : ProcEvent := ⟨.receive, channel, message⟩
    obtain ⟨next, move⟩ := Configuration.move_of_local (event := action) receive (fun _ => ⟨rest, concrete⟩)
    exact ⟨action, next, move, rfl, rfl, fun _ => erased⟩

/-- Preservation along a maximal execution. Each type step is labelled by
the erased process event. An ended process execution has no hidden type
transition left, because every enabled type action can be served. -/
theorem Configuration.execution_preservation (run : Cfsm.Execution ProcStep)
    {types : Types} (typed : (run.states 0).Implements types) :
    ∃ erased : Cfsm.Execution TypeStep,
      erased.states 0 = types ∧ (∀ i, erased.events i = (run.events i).map Event.erase) ∧
      ∀ i, (run.states i).Implements (erased.states i) := by
  apply run.simulate Event.erase Configuration.Implements Configuration.step_preservation ?_ typed
  intro _ _ event after implements ready
  obtain ⟨moved, residual, performed, _⟩ := Configuration.canServe implements ready
  exact ⟨moved, residual, performed⟩

/-- Fairness survives erasure. Every enabled type request has a concrete
request on the same channel and in the same direction. -/
theorem Configuration.erased_fair {run : Cfsm.Execution ProcStep}
    {erased : Cfsm.Execution TypeStep}
    (fair : run.Fair) (events : ∀ i, erased.events i = (run.events i).map Event.erase)
    (typed : ∀ i, (run.states i).Implements (erased.states i)) : erased.Fair := by
  apply fair.simulate events typed Configuration.canServe
  intro later requested serves
  exact ⟨serves.1, serves.2.1, fun receives => congrArg Message.erase (serves.2.2 receives)⟩

namespace Async

theorem WaitsFor.type_ready {program : Proc (Fin n) Label Value 0} {peer : Fin n}
    {type : Scoped.Async.Endpoint n Label SortName}
    (waiting : WaitsFor program peer) (typed : Typed program type) :
    Scoped.Local.Ready type .receive peer := by
  obtain ⟨_, exposure⟩ := waiting
  obtain ⟨_, visible, headTyped⟩ := exposure.typed_head typed
  cases headTyped with
  | recv inputs => exact ⟨_, _, _, visible.step (.select .here)⟩

/-- Every exposed input and queued concrete message is eventually received
on every fair execution of this process network. -/
def ProcessLive (network : Configuration n Label Value) : Prop :=
  Cfsm.Live Configuration.step Configuration.queues
    (fun state channel => WaitsFor (state.programs channel.receiver) channel.sender) network

/-- Liveness of an individual process execution survives the erasure of
payload values. Its typing witness relates both queue heads and waiting
receivers to the corresponding state in the erased execution. -/
theorem erased_execution_live {run : Cfsm.Execution ProcStep} {erased : Cfsm.Execution TypeStep}
    (live : run.Live Configuration.queues
      (fun state channel => WaitsFor (state.programs channel.receiver) channel.sender))
    (events : ∀ time, erased.events time = (run.events time).map Event.erase)
    (typed : ∀ time, (run.states time).Implements (erased.states time)) :
    erased.Live Scoped.Async.Configuration.queues TypeWaitsFor := by
  constructor
  · intro time channel signature rest queued
    have concrete := (typed time).2 channel
    rw [queued] at concrete
    obtain ⟨message, tail, head, same, _⟩ := List.map_eq_cons_iff.mp concrete
    obtain ⟨later, order, received⟩ := live.1 time channel message tail head
    refine ⟨later, order, ?_⟩
    simp [events, received, Event.erase, same]
  · intro time channel waiting
    obtain ⟨_, _, _, step⟩ := waiting
    have concrete := ((typed time).1 channel.receiver).receive_exposed step
    obtain ⟨later, order, message, received⟩ := live.2 time channel concrete
    refine ⟨later, order, message.erase, ?_⟩
    simp [events, received, Event.erase]

/-- Every well-typed candidate implementation preserves fair FIFO liveness
with the peers and queues of an accepting context. -/
def LiveReplacementAt [DecidableEq Label] (context : Sync.Context n Label Value)
    (queues : Cfsm.Queues n (Message Label Value)) (candidate expected : Scoped.Async.Endpoint n Label SortName) :
    Prop :=
  Accepts context queues expected →
    ∀ program, Typed program candidate → ProcessLive ⟨context.plug program, queues⟩

/-- The progress of the erased run carries back to concrete queue heads
and to the receivers waiting in its implementing programs. -/
theorem process_execution_live_of_erased {run : Cfsm.Execution ProcStep} {erased : Cfsm.Execution TypeStep}
    (progress : erased.Live Scoped.Async.Configuration.queues TypeWaitsFor)
    (events : ∀ time, erased.events time = (run.events time).map Event.erase)
    (implements : ∀ time, (run.states time).Implements (erased.states time)) :
    run.Live Configuration.queues (fun state channel => WaitsFor (state.programs channel.receiver) channel.sender) := by
  constructor
  · intro i channel message tail queued
    have erasedHead : (erased.states i).queues channel = message.erase :: tail.map Message.erase := by
      rw [← (implements i).2 channel, queued, List.map_cons]
    obtain ⟨j, later, receives⟩ := progress.1 i channel message.erase (tail.map Message.erase) erasedHead
    rw [events] at receives
    obtain ⟨event, emitted, exactEvent⟩ := Option.map_eq_some_iff.mp receives
    obtain ⟨direction, actualChannel, concrete⟩ := event
    have receives : direction = .receive := congrArg Cfsm.Event.direction exactEvent
    have sameChannel : actualChannel = channel := congrArg Cfsm.Event.channel exactEvent
    subst direction
    subst actualChannel
    obtain ⟨k, first, _, atHead⟩ :=
      run.first_receive_head Configuration.queues (fun move => move.2.2) queued later emitted
    exact ⟨k, first, atHead⟩
  · intro i channel waiting
    obtain ⟨j, later, payload, receives⟩ :=
      progress.2 i channel (waiting.type_ready ((implements i).1 channel.receiver))
    rw [events] at receives
    obtain ⟨event, emitted, exactEvent⟩ := Option.map_eq_some_iff.mp receives
    obtain ⟨direction, actualChannel, concrete⟩ := event
    have receives : direction = .receive := congrArg Cfsm.Event.direction exactEvent
    have sameChannel : actualChannel = channel := congrArg Cfsm.Event.channel exactEvent
    subst direction
    subst actualChannel
    exact ⟨j, later, concrete, emitted⟩

/-- A live queue-typed network inherits both liveness obligations, even
when its processes select a particular output branch. -/
theorem TypeLive.processLive {network : Configuration n Label Value}
    {types : Scoped.Async.Configuration n Label SortName}
    (live : TypeLive types) (typed : network.Implements types) : ProcessLive network := by
  intro run starts fair
  obtain ⟨erased, begins, events, implements⟩ := Configuration.execution_preservation run (starts.symm ▸ typed)
  have progress := live erased begins (Configuration.erased_fair fair events implements)
  exact process_execution_live_of_erased progress events implements

end Async
end Mpst.Process
