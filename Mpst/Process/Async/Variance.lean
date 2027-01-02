import Mpst.Process.Async.Execution
import Mpst.Scoped.Async.Association.Context.Erasure

namespace Mpst.Process

open Scoped.Async.Association

variable {n depth : Nat} {Role Label SortName : Type} {Value : SortName → Type}
variable {subsort : SortName → SortName → Prop}

/-- A value interpretation of ground subsorting. -/
abbrev PayloadCast (subsort : SortName → SortName → Prop) (Value : SortName → Type) :=
  ∀ actual accepted, subsort actual accepted → Value actual → Value accepted

/-- Equality subsorting has the canonical dependent value transport. -/
def PayloadCast.equality (Value : SortName → Type) : PayloadCast Eq Value :=
  fun _ _ same value => same ▸ value

/-- Convert a tuple componentwise to a compatible receive signature. -/
def Payload.upcast (cast : PayloadCast subsort Value) :
    {actual accepted : List SortName} → PayloadSubsort subsort actual accepted →
      Payload Value actual → Payload Value accepted
  | [], [], _, _ => ()
  | [], _ :: _, fits, _ => False.elim (by cases fits)
  | _ :: _, [], fits, _ => False.elim (by cases fits)
  | _ :: _, _ :: _, fits, payload =>
    (cast _ _ (by cases fits with | cons head _ => exact head) payload.1,
      upcast cast (by cases fits with | cons _ tail => exact tail) payload.2)

/-- An input receives the original label and the values interpreted at its
own declared sorts. The wire message itself is unchanged. -/
def Message.upcast (cast : PayloadCast subsort Value) (wire : Message Label Value)
    {accepted : List SortName} (fits : PayloadSubsort subsort wire.sorts accepted) : Message Label Value :=
  ⟨wire.label, accepted, Payload.upcast cast fits wire.payload⟩

private theorem Payload.upcast_eq_self (sorts : List SortName) (fits : PayloadSubsort Eq sorts sorts)
    (payload : Payload Value sorts) : Payload.upcast (PayloadCast.equality Value) fits payload = payload := by
  induction sorts with
  | nil => cases payload; rfl
  | cons first rest ih =>
    change Value first × Payload Value rest at payload
    rcases payload with ⟨value, tail⟩
    simp [Payload.upcast, PayloadCast.equality, ih] <;> rfl

@[simp] theorem Message.upcast_eq (wire : Message Label Value) {accepted : List SortName}
    (fits : PayloadSubsort Eq wire.sorts accepted) : wire.upcast (PayloadCast.equality Value) fits = wire := by
  have same := ListRelated.eq_iff.mp fits
  subst accepted
  cases wire with
  | mk label sorts payload => simp [Message.upcast, Payload.upcast_eq_self]

inductive Message.Adapted (cast : PayloadCast subsort Value) (wire : Message Label Value) :
    Direction → Message Label Value → Prop where
  | send : Adapted cast wire .send wire
  | receive {accepted : List SortName} (fits : PayloadSubsort subsort wire.sorts accepted) :
      Adapted cast wire .receive (wire.upcast cast fits)

theorem Message.Adapted.label_eq {cast : PayloadCast subsort Value} {wire accepted : Message Label Value}
    {direction : Direction} (adapts : Adapted cast wire direction accepted) : wire.label = accepted.label := by
  cases adapts <;> rfl

/-- Outgoing payloads are exact, while incoming ones can be narrower than
what the receiving endpoint declares. -/
def SignatureFits (subsort : SortName → SortName → Prop) (direction : Direction)
    (wire accepted : List SortName) : Prop :=
  match direction with
  | .send => wire = accepted
  | .receive => PayloadSubsort subsort wire accepted

theorem Message.Adapted.sorts {cast : PayloadCast subsort Value} {wire accepted : Message Label Value}
    {direction : Direction} (adapts : Adapted cast wire direction accepted) :
    SignatureFits subsort direction wire.sorts accepted.sorts := by
  cases adapts with
  | send => rfl
  | receive fits => exact fits

/-- The existing local communication semantics with a variance-aware input
boundary. The receive event carries the original queued message. -/
def StepWith (cast : PayloadCast subsort Value) (peer : Role) (wire : Message Label Value)
    (direction : Direction) (before after : Proc Role Label Value depth) : Prop :=
  ∃ accepted, Message.Adapted cast wire direction accepted ∧ Step peer accepted direction before after

theorem StepWith.eq_iff {peer : Role} {wire : Message Label Value} {direction : Direction}
    {before after : Proc Role Label Value depth} :
    StepWith (PayloadCast.equality Value) peer wire direction before after ↔
      Step peer wire direction before after := by
  constructor
  · rintro ⟨accepted, adapts, step⟩
    cases adapts with
    | send => exact step
    | receive fits => simpa only [Message.upcast_eq] using step
  · intro step
    cases direction with
    | send => exact ⟨wire, .send, step⟩
    | receive =>
      let fits := ListRelated.refl (fun _ : SortName => rfl) wire.sorts
      exact ⟨_, .receive fits, by simpa only [Message.upcast_eq] using step⟩

local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "ProcEvent" => Event n Label Value
local notation "TypeEvent" => Scoped.Async.FifoEvent n Label SortName
local notation "Context" => TypingContext n Label SortName (Scoped.Async.Endpoint n Label SortName)

/-- Queue operations retain the concrete wire message, and only the
receiving continuation sees its upcast value. -/
def Configuration.stepWith (cast : PayloadCast subsort Value) (event : ProcEvent)
    (before after : Network) : Prop :=
  StepWith cast (Scoped.Async.peer event.erase) event.message event.direction
      (before.programs event.subject) (after.programs event.subject) ∧
    (∀ role, role ≠ event.subject → after.programs role = before.programs role) ∧
    Cfsm.QueueStep event before.queues after.queues

theorem Configuration.stepWith_eq_iff {event : ProcEvent} {before after : Network} :
    stepWith (PayloadCast.equality Value) event before after ↔ step event before after := by
  unfold stepWith step
  rw [StepWith.eq_iff]

/-- One process step has a typing-context step with the signature accepted
by the active endpoint and the actual wire payload in the FIFO witness. -/
theorem Configuration.stepWith_preservation {cast : PayloadCast subsort Value} {event : ProcEvent}
    {before after : Network} {types : Types}
    (move : stepWith cast event before after) (typed : before.Implements types) :
    ∃ residual : Types, ∃ action : TypeEvent,
      ContextStep subsort Scoped.Local.observes action (TypingContext.ofConfiguration types)
        (TypingContext.ofConfiguration residual) ∧ after.Implements residual ∧
      action.direction = event.direction ∧ action.channel = event.channel ∧ action.message.1 = event.message.label ∧
      SignatureFits subsort event.direction event.message.sorts action.message.2 := by
  obtain ⟨accepted, adapts, localMove⟩ := move.1
  obtain ⟨nextType, typeMove, nextTyped⟩ := localMove.preservation (typed.1 event.subject)
  let action : TypeEvent := ⟨event.direction, event.channel, accepted.erase⟩
  let next : Scoped.Async.Endpoints n Label SortName :=
    fun role => if role = event.subject then nextType else types.endpoints role
  let residual : Types := ⟨next, fun channel => (after.queues channel).map Message.erase⟩
  refine ⟨residual, action, ⟨?_, ?_, ?_⟩, ⟨?_, fun _ => rfl⟩, rfl, rfl, adapts.label_eq.symm, adapts.sorts⟩
  · refine ⟨_, nextType, rfl, ?_, Scoped.Local.observes_step_iff.mpr typeMove⟩
    simp [TypingContext.ofConfiguration_endpoint, residual, next, action, Cfsm.Event.subject]
  · intro role different
    change role ≠ event.subject at different
    simp [TypingContext.ofConfiguration_endpoint, residual, next, different]
  · refine ⟨event.message.sorts, ?_, ?_⟩
    · have comparison := adapts.sorts
      cases direction : event.direction with
      | send => simpa [SignatureFits, action, Message.erase, direction] using comparison
      | receive => exact ⟨rfl, by simpa [SignatureFits, action, Message.erase, direction] using comparison⟩
    · have fifo := move.2.2.map_messages Message.erase
      rw [funext typed.2] at fifo
      have same : { action with message := (action.message.1, event.message.sorts) } = event.erase := by
        simp [action, Event.erase, Message.erase, adapts.label_eq]
      rw [same]
      apply (SenderQueues.step_iff_fifo_step event.erase (SenderQueues.ofFifos_valid types.queues)
        (SenderQueues.ofFifos_valid residual.queues)).mpr
      simpa [Event.erase, residual] using fifo
  · intro role
    by_cases active : role = event.subject
    · subst role
      simpa [residual, next] using nextTyped
    · simpa [residual, next, active, move.2.1 role active] using typed.1 role

private theorem Configuration.moveWith_of_local {cast : PayloadCast subsort Value}
    {network : Network} {event : ProcEvent} {program : Proc (Fin n) Label Value 0}
    (move : StepWith cast (Scoped.Async.peer event.erase) event.message event.direction
      (network.programs event.subject) program)
    (head : event.direction = .receive → ∃ rest, network.queues event.channel = event.message :: rest) :
    ∃ next, Configuration.stepWith cast event network next := by
  obtain ⟨queues, advanced⟩ := Cfsm.QueueStep.exists_of_enabled event network.queues head
  let programs : Programs n Label Value :=
    fun role => if role = event.subject then program else network.programs role
  exact ⟨⟨programs, queues⟩, by simpa [programs] using move,
    fun role idle => by simp [programs, idle], advanced⟩

/-- Any compatible type communication is enabled in its implementing
processes, up to the sender's committed branch choice. -/
theorem Configuration.canServeWith (cast : PayloadCast subsort Value) {network : Network}
    {types : Types} {target : Context} {event : TypeEvent}
    (typed : network.Implements types)
    (enabled : ContextStep subsort Scoped.Local.observes event (TypingContext.ofConfiguration types) target) :
    ∃ performed : ProcEvent, ∃ next, Configuration.stepWith cast performed network next ∧
      (eraseEventPayloads performed.erase).Serves (eraseEventPayloads event) := by
  obtain ⟨source, nextType, first, _, observed⟩ := enabled.endpoints
  obtain rfl := Option.some.inj first.symm
  have localStep := Scoped.Local.observes_step_iff.mp observed
  obtain ⟨direction, channel, payload⟩ := event
  cases direction with
  | send =>
    obtain ⟨message, program, send⟩ := (typed.1 channel.sender).send_ready localStep
    let actual : ProcEvent := ⟨.send, channel, message⟩
    obtain ⟨next, moved⟩ := Configuration.moveWith_of_local (event := actual) (cast := cast)
      (program := program) ⟨message, .send, send⟩ (by intro impossible; cases impossible)
    exact ⟨actual, next, moved, rfl, rfl, by intro impossible; cases impossible⟩
  | receive =>
    obtain ⟨actualSorts, _, compatible, queued⟩ := enabled.receive_fifo subsort Scoped.Local.observes rfl
    rw [TypingContext.ofConfiguration_queues, SenderQueues.fifos_ofFifos] at queued
    obtain ⟨wire, rest, concrete, erased, _⟩ := List.map_eq_cons_iff.mp ((typed.2 channel).trans queued)
    have fits : PayloadSubsort subsort wire.sorts payload.2 := by
      have same := congrArg Prod.snd erased
      change wire.sorts = actualSorts at same
      exact same.symm ▸ compatible
    let accepted := wire.upcast cast fits
    have label : wire.label = payload.1 := congrArg Prod.fst erased
    have input : Scoped.Local.Step .receive channel.sender accepted.label accepted.sorts
        (types.endpoints channel.receiver) nextType := by
      simpa [accepted, Message.upcast, label, Scoped.Async.peer, Cfsm.Event.subject] using localStep
    obtain ⟨program, receive, _⟩ := (typed.1 channel.receiver).receive_ready input
    let actual : ProcEvent := ⟨.receive, channel, wire⟩
    obtain ⟨next, moved⟩ := Configuration.moveWith_of_local (event := actual) (cast := cast)
      (program := program) ⟨accepted, .receive fits, receive⟩ (fun _ => ⟨rest, concrete⟩)
    exact ⟨actual, next, moved, rfl, rfl, fun _ => by simp [actual, eraseEventPayloads, eraseMessagePayload, Event.erase, Message.erase, label]⟩

end Mpst.Process
