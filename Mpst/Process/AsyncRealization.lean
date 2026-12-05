import Mpst.Process.AsyncSafety
import Mpst.Process.Characteristic

namespace Mpst.Process.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName
local notation "TypeStep" => Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)
local notation "Network" => Configuration n Label Value

/-- Choose a concrete payload for a label and sort signature. -/
def defaultMessage (value : ∀ sort, Value sort) (message : Label × List SortName) : Message Label Value :=
  ⟨message.1, message.2, defaultPayload value message.2⟩

@[simp] theorem erase_defaultMessage (value : ∀ sort, Value sort) (message : Label × List SortName) :
    (defaultMessage value message).erase = message := by cases message; rfl

/-- Populate the FIFO queues with concrete values for their signatures. -/
def defaultQueues (value : ∀ sort, Value sort) (types : Types) : Cfsm.Queues n (Message Label Value) :=
  fun channel => (types.queues channel).map (defaultMessage value)

def defaultEvent (value : ∀ sort, Value sort) (event : Fifo) : Event n Label Value :=
  ⟨event.direction, event.channel, defaultMessage value event.message⟩

@[simp] theorem erase_defaultEvent (value : ∀ sort, Value sort) (event : Fifo) :
    (defaultEvent value event).erase = event := by
  obtain ⟨direction, channel, label, sorts⟩ := event
  rfl

@[simp] theorem erase_defaultQueues (value : ∀ sort, Value sort) (types : Types) (channel : Cfsm.Channel n) :
    (defaultQueues value types channel).map Message.erase = types.queues channel := by
  simp [defaultQueues, List.map_map, Function.comp_def]

private theorem realize_fifo_step (value : ∀ sort, Value sort) {before after : Types} {event : Fifo}
    {programs : Programs n Label Value} (typed : ∀ role, Typed (programs role) (after.endpoints role))
    (move : Scoped.Async.Configuration.step event before after) :
    ∃ source : Programs n Label Value, (∀ role, Typed (source role) (before.endpoints role)) ∧
      Configuration.step (defaultEvent value event)
        ⟨source, defaultQueues value before⟩ ⟨programs, defaultQueues value after⟩ := by
  obtain ⟨program, atType, advances⟩ := Process.realize_step value (typed event.subject)
    (message := defaultMessage value event.message) (move := move.1)
  let source : Programs n Label Value := fun role => if role = event.subject then program else programs role
  refine ⟨source, ?_, ⟨?_, ?_, move.2.2.map_messages (defaultMessage value)⟩⟩
  · intro role
    by_cases active : role = event.subject
    · subst role
      simpa [source] using atType
    · simpa [source, active, move.2.1 role active] using typed role
  · change Step (Scoped.Async.peer (defaultEvent value event).erase) (defaultMessage value event.message)
      event.direction (source event.subject) (programs event.subject)
    rw [erase_defaultEvent]
    simpa only [source, ite_true] using advances
  · intro role inactive
    have different : role ≠ event.subject := inactive
    simp [source, different]

/-- Realize a finite FIFO type run with well-typed processes and concrete
payloads, ending at the prescribed continuation programs. -/
theorem realize_fifo_run (value : ∀ sort, Value sort) {before after : Types} {trace : List Fifo}
    {programs : Programs n Label Value} (typed : ∀ role, Typed (programs role) (after.endpoints role))
    (run : Run Scoped.Async.Configuration.step trace before after) :
    ∃ source : Programs n Label Value, (∀ role, Typed (source role) (before.endpoints role)) ∧
      Run Configuration.step (trace.map (defaultEvent value))
        ⟨source, defaultQueues value before⟩ ⟨programs, defaultQueues value after⟩ := by
  induction run with
  | empty => exact ⟨programs, typed, .empty⟩
  | cons first _ ih =>
    obtain ⟨middle, aligned, rest⟩ := ih typed
    obtain ⟨source, types, step⟩ := realize_fifo_step value aligned first
    exact ⟨source, types, .cons step rest⟩

private theorem realize_fifo_replacement [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {original after : Types} {candidate : Scoped.Async.Endpoint n Label SortName}
    {trace : List Fifo} {programs : Programs n Label Value}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original hole candidate) after)
    (typed : ∀ role, Typed (programs role) (after.endpoints role)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ Run Configuration.step (trace.map (defaultEvent value))
        ⟨context.plug program, defaultQueues value original⟩ ⟨programs, defaultQueues value after⟩ := by
  obtain ⟨source, allTyped, steps⟩ := realize_fifo_run value typed run
  let context : Sync.Context n Label Value := ⟨hole, fun role _ => source role⟩
  have accepted : Accepts context (defaultQueues value original) (original.endpoints hole) := by
    refine ⟨?_, original.endpoints, rfl, valid, ?_, ?_⟩
    · intro channel sender
      simp [defaultQueues, empty channel sender]
    · have same : (fun channel => (defaultQueues value original channel).map Message.erase) = original.queues :=
        funext (erase_defaultQueues value original)
      exact same.symm ▸ live
    · intro role other
      simpa [context, replaceEndpoint, other] using allTyped role
  have candidateTyped : Typed (source hole) candidate := by
    simpa [replaceEndpoint] using allTyped hole
  have plugged : context.plug (source hole) = source := by
    funext role
    by_cases same : role = hole
    · subst role
      simp [context, Sync.Context.plug]
    · simp [context, Sync.Context.plug, same]
  have queues : defaultQueues value (replaceEndpoint original hole candidate) = defaultQueues value original := rfl
  refine ⟨context, source hole, rfl, accepted, candidateTyped, ?_⟩
  rw [plugged]
  exact queues ▸ steps

/-- A finite typed replacement run ending in a concrete communication error
gives an operational counterexample in the original live context. -/
theorem exists_error_replacement_of_fifo_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {original after : Types} {candidate : Scoped.Async.Endpoint n Label SortName}
    {trace : List Fifo} {programs : Programs n Label Value}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run TypeStep trace (replaceEndpoint original hole candidate) after)
    (typed : ∀ role, Typed (programs role) (after.endpoints role))
    (err : Error ⟨programs, defaultQueues value after⟩) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, defaultQueues value original⟩ := by
  obtain ⟨context, program, atHole, accepts, candidateTyped, ran⟩ :=
    realize_fifo_replacement value valid live empty run typed
  exact ⟨context, program, atHole, accepts, candidateTyped, ⟨_, _, ran, err⟩⟩

/-- If every fair type continuation fails to drain the buffers, the
finite replacement run gives a concrete process liveness failure. -/
theorem exists_nonlive_replacement_of_no_draining_extension [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {original after : Types} {candidate : Scoped.Async.Endpoint n Label SortName}
    {trace : List Fifo}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run TypeStep trace (replaceEndpoint original hole candidate) after)
    (undrained : ∀ continuation : Cfsm.Execution TypeStep, continuation.states 0 = after →
      continuation.Fair → ¬ continuation.Drains Scoped.Async.Configuration.queues) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, defaultQueues value original⟩ := by
  let final : Network := ⟨fun role => characteristic value (after.endpoints role), defaultQueues value after⟩
  have finalTyped : final.Implements after :=
    ⟨fun _ => characteristic_typed value _, erase_defaultQueues value after⟩
  obtain ⟨context, program, atHole, accepts, candidateTyped, ran⟩ :=
    realize_fifo_replacement value valid live empty run finalTyped.1
  refine ⟨context, program, atHole, accepts, candidateTyped, ?_⟩
  intro initiallyLive
  have finalLive : ProcessLive final := Cfsm.Live.after_run Configuration.persistent initiallyLive ran
  obtain ⟨execution, begins, fair⟩ := Configuration.exists_fair final
  obtain ⟨erased, erasedBegins, events, implements⟩ :=
    Configuration.execution_preservation execution (begins.symm ▸ finalTyped)
  apply undrained erased erasedBegins (Configuration.erased_fair fair events implements)
  intro time channel signature rest queued
  have concrete := (implements time).2 channel
  rw [queued] at concrete
  obtain ⟨message, tail, atHead, same, _⟩ := List.map_eq_cons_iff.mp concrete
  obtain ⟨later, order, received⟩ := (finalLive execution begins fair).1 time channel message tail atHead
  refine ⟨later, order, ?_⟩
  simp [events, received, Event.erase, same]

/-- A queued head that no fair type continuation receives witnesses a
concrete process liveness failure in the original accepting context. -/
theorem exists_nonlive_replacement_of_undelivered_head [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {original after : Types} {candidate : Scoped.Async.Endpoint n Label SortName}
    {trace : List Fifo} {channel : Cfsm.Channel n} {head : Label × List SortName} {tail : List (Label × List SortName)}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run TypeStep trace (replaceEndpoint original hole candidate) after)
    (queued : after.queues channel = head :: tail)
    (undelivered : ∀ continuation : Cfsm.Execution TypeStep, continuation.states 0 = after →
      continuation.Fair → ∀ time, continuation.events time ≠ some ⟨.receive, channel, head⟩) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, defaultQueues value original⟩ := by
  apply exists_nonlive_replacement_of_no_draining_extension value valid live empty run
  intro continuation begins fair drains
  obtain ⟨time, _, moves⟩ := drains 0 channel head tail (begins.symm ▸ queued)
  exact undelivered continuation begins fair time moves

end Mpst.Process.Async
