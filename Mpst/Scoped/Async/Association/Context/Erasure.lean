import Mpst.Scoped.Async.Association.Context.Properties
import Mpst.Scoped.Async.Association.Liveness.Definition
import Mpst.Scoped.Async.Association.Projection.PayloadErasure

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (Action)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "Context" => TypingContext n Label SortName Endpoint
local notation "ErasedContext" => TypingContext n Label Unit Endpoint
local notation "Fifo" => FifoEvent n Label SortName

/-- Drop a queued or communicated message's payload sorts. -/
def eraseMessagePayload (message : Label × List SortName) : Label × List Unit :=
  (message.1, [])

/-- Keep the direction, channel and label of an event. -/
def eraseEventPayloads (event : Fifo) : FifoEvent n Label Unit :=
  ⟨event.direction, event.channel, eraseMessagePayload event.message⟩

/-- Erase queue payloads and keep each endpoint state. Its observed
payloads are erased by the accompanying observer. -/
def TypingContext.erasePayloads (context : Context) : ErasedContext :=
  fun role => (context role).map fun entry =>
    (entry.1.map fun message => (message.1, eraseMessagePayload message.2), entry.2)

@[simp] theorem TypingContext.endpoint_erasePayloads (context : Context) (role : Fin n) :
    context.erasePayloads.endpoint role = context.endpoint role := by
  cases found : context role <;> simp [TypingContext.endpoint, TypingContext.erasePayloads, found]

@[simp] theorem TypingContext.isSome_erasePayloads (context : Context) (role : Fin n) :
    (context.erasePayloads role).isSome = (context role).isSome := by
  cases found : context role <;> simp [TypingContext.erasePayloads, found]

theorem TypingContext.queues_erasePayloads (context : Context) :
    context.erasePayloads.queues = context.queues.map eraseMessagePayload := by
  funext role
  cases found : context role <;> simp [TypingContext.queues, TypingContext.erasePayloads, SenderQueues.map, found]

theorem TypingContext.fifo_erasePayloads (context : Context) (channel : Cfsm.Channel n) :
    context.erasePayloads.queues.fifos channel = (context.queues.fifos channel).map eraseMessagePayload := by
  rw [TypingContext.queues_erasePayloads, SenderQueues.fifos_map]

/-- Every context step projects to a payload-free step of the same
endpoint states. -/
theorem ContextStep.erasePayloads {before after : Context} {event : Fifo}
    (moved : ContextStep subsort observe event before after) :
    ContextStep Eq observe.erasePayloads (eraseEventPayloads event) before.erasePayloads after.erasePayloads := by
  have subject : (eraseEventPayloads event).subject = event.subject := rfl
  constructor
  · obtain ⟨source, next, present, nextPresent, head, seen, chosen⟩ := moved.endpoints
    let action : Action (Fin n) Label SortName := ⟨event.direction, Async.peer event, event.message.1, event.message.2⟩
    have mapped := Local.Head.Step.erasePayloads_map (action := action) chosen id
    refine ⟨source, next, ?_, ?_, head.erasePayloads, ⟨head, seen, rfl⟩, ?_⟩
    · simpa only [subject, TypingContext.endpoint_erasePayloads] using present
    · simpa only [subject, TypingContext.endpoint_erasePayloads] using nextPresent
    · simpa [action, Action.erasePayloads, eraseEventPayloads, eraseMessagePayload, Async.peer] using mapped
  · intro role away
    simpa only [TypingContext.endpoint_erasePayloads] using moved.unchanged role away
  · obtain ⟨payloads, fits, queued⟩ := moved.queued
    refine ⟨[], ?_, ?_⟩
    · cases direction : event.direction with
      | send => simp [eraseEventPayloads, eraseMessagePayload, direction]
      | receive =>
        rw [direction] at fits
        simpa [eraseEventPayloads, eraseMessagePayload, direction] using
          (show (before event.channel.sender).isSome ∧ PayloadSubsort Eq ([] : List Unit) [] from
            ⟨fits.1, .nil⟩)
    · rw [TypingContext.queues_erasePayloads, TypingContext.queues_erasePayloads]
      exact SenderQueues.step_map eraseMessagePayload queued

/-- Recover the payload of the typed FIFO head for an erased head label. -/
theorem TypingContext.fifo_head_before_erasure {before : Context} {channel : Cfsm.Channel n}
    {message : Label × List Unit} {rest : List (Label × List Unit)}
    (queued : before.erasePayloads.queues.fifos channel = message :: rest) :
    ∃ payload remaining, before.queues.fifos channel = (message.1, payload) :: remaining := by
  rw [TypingContext.fifo_erasePayloads] at queued
  cases contents : before.queues.fifos channel with
  | nil => simp [contents] at queued
  | cons first tail =>
    rw [contents, List.map_cons] at queued
    have same := congrArg Prod.fst (List.cons.inj queued).1
    change first.1 = message.1 at same
    exact ⟨first.2, tail, congrArg (· :: tail) (Prod.ext same rfl)⟩

/-- In a safe context, every enabled payload-free event comes from an
enabled typed event. The compatible receive branch is supplied by safety. -/
theorem ContextStep.enabled_before_erasure {before : Context} {erasedAfter : ErasedContext}
    {event : FifoEvent n Label Unit}
    (safe : ContextSafe (subsort := subsort) (observe := observe) before)
    (moved : ContextStep Eq observe.erasePayloads event before.erasePayloads erasedAfter) :
    ∃ actual after, eraseEventPayloads actual = event ∧ ContextStep subsort observe actual before after := by
  obtain ⟨source, _, present, _, head, ⟨typedHead, seen, rfl⟩, chosen⟩ := moved.endpoints
  rw [TypingContext.endpoint_erasePayloads] at present
  let erasedAction : Action (Fin n) Label Unit := ⟨event.direction, Async.peer event, event.message.1, event.message.2⟩
  obtain ⟨actual, same, step⟩ := Local.Head.Step.of_erased (action := erasedAction) chosen
  have dir : actual.direction = event.direction := congrArg Action.direction same
  have peer : actual.peer = Async.peer event := congrArg Action.peer same
  have label : actual.label = event.message.1 := congrArg Action.label same
  have payload : ([] : List Unit) = event.message.2 := congrArg Action.sorts same
  rw [dir, peer, label] at step
  obtain ⟨direction, channel, name, sorts⟩ := event
  change [] = sorts at payload
  subst sorts
  cases direction with
  | send =>
    obtain ⟨after, performed⟩ := ContextStep.send_of_endpoint (subsort := subsort) present ⟨typedHead, seen, step⟩
    exact ⟨_, after, rfl, performed⟩
  | receive =>
    obtain ⟨_, senderPresent, _, fifo⟩ := moved.receive_fifo Eq observe.erasePayloads rfl
    obtain ⟨payload, _, queued⟩ := TypingContext.fifo_head_before_erasure fifo
    cases step with
    | choose _ =>
      obtain ⟨alt, offered, sameLabel, accepts⟩ := safe .empty present seen queued
      have action : Local.ObservedStep observe .receive channel.sender name alt.sorts source alt.next := by
        refine ⟨_, seen, .choose ?_⟩
        obtain ⟨altLabel, altSorts, altNext⟩ := alt
        change name = altLabel at sameLabel
        simpa only [sameLabel] using offered
      obtain ⟨after, performed⟩ := ContextStep.receive_of_endpoint present action
        (by simpa only [TypingContext.isSome_erasePayloads] using senderPresent) accepts queued
      exact ⟨_, after, rfl, performed⟩

private theorem safe_after_run {before after : Context} {trace}
    (safe : ContextSafe (subsort := subsort) (observe := observe) before)
    (run : Run (ContextStep subsort observe) trace before after) :
    ContextSafe (subsort := subsort) (observe := observe) after :=
  fun continuation => safe (run.append continuation)

/-- A safe fair execution projects to a fair payload-free execution,
including finite maximal runs. -/
def _root_.Mpst.Cfsm.Execution.eraseContextPayloads
    (run : Cfsm.Execution (ContextStep subsort observe))
    (safe : ContextSafe (subsort := subsort) (observe := observe) (run.states 0)) :
    Cfsm.Execution (ContextStep Eq observe.erasePayloads) where
  states i := (run.states i).erasePayloads
  events i := (run.events i).map eraseEventPayloads
  follows i := by
    have moved := run.follows i
    cases emitted : run.events i with
    | none =>
      rw [emitted] at moved
      simp only [Option.map_none, Cfsm.ExecutionStep]
      refine ⟨congrArg TypingContext.erasePayloads moved.1, ?_⟩
      intro event after active
      obtain ⟨actual, residual, _, step⟩ := active.enabled_before_erasure (safe_after_run safe (run.traceBefore_runs i))
      exact moved.2 actual residual step
    | some event =>
      rw [emitted] at moved
      simpa only [emitted, Option.map_some, Cfsm.ExecutionStep] using moved.erasePayloads

theorem eraseContextPayloads_fair
    {run : Cfsm.Execution (ContextStep subsort observe)}
    (safe : ContextSafe (subsort := subsort) (observe := observe) (run.states 0)) (fair : run.Fair) :
    (Cfsm.Execution.eraseContextPayloads run safe).Fair := by
  intro i event after moved
  obtain ⟨actual, residual, same, step⟩ := moved.enabled_before_erasure (safe_after_run safe (run.traceBefore_runs i))
  obtain ⟨j, waited, later, emitted, serves⟩ := fair i actual residual step
  have performed : (Cfsm.Execution.eraseContextPayloads run safe).events j = some (eraseEventPayloads later) := by
    change (run.events j).map eraseEventPayloads = _
    rw [emitted]
    rfl
  refine ⟨j, waited, eraseEventPayloads later, performed, same ▸ ?_⟩
  exact ⟨serves.1, serves.2.1, fun receive => congrArg eraseMessagePayload (serves.2.2 receive)⟩

private theorem typed_receive_of_erased {run : Cfsm.Execution (ContextStep subsort observe)}
    {i : Nat} {channel : Cfsm.Channel n} {label : Label} {sorts : List Unit}
    (emitted : (run.events i).map eraseEventPayloads = some ⟨.receive, channel, label, sorts⟩) :
    ∃ actual : List SortName, run.events i = some ⟨.receive, channel, label, actual⟩ := by
  obtain ⟨⟨direction, actualChannel, name, payload⟩, fired, erased⟩ := Option.map_eq_some_iff.mp emitted
  obtain ⟨rfl, rfl, message⟩ := Cfsm.Event.mk.inj erased
  have nameEq : name = label := congrArg Prod.fst message
  subst name
  exact ⟨payload, fired⟩

/-- Payload-free liveness proves typed liveness of a safe context. Safety
ensures the payload-free scheduler cannot enable a blocked typed input. -/
theorem ContextLive.of_payload_erasure {before : Context}
    (safe : ContextSafe (subsort := subsort) (observe := observe) before)
    (erasedLive : ContextLive (subsort := Eq) (observe := observe.erasePayloads) before.erasePayloads) :
    ContextLive (subsort := subsort) (observe := observe) before := by
  intro run starts fair
  have atStart : ContextSafe (subsort := subsort) (observe := observe) (run.states 0) := starts.symm ▸ safe
  let erased := Cfsm.Execution.eraseContextPayloads run atStart
  have live := erasedLive erased (congrArg TypingContext.erasePayloads starts) (eraseContextPayloads_fair atStart fair)
  constructor
  · intro i channel label sorts rest queued
    have erasedQueued : (erased.states i).queues.fifos channel = (label, []) :: rest.map eraseMessagePayload := by
      change (run.states i).erasePayloads.queues.fifos channel = _
      rw [TypingContext.fifo_erasePayloads, queued]
      rfl
    obtain ⟨j, later, _, consumed⟩ := live.queued i channel label [] _ erasedQueued
    exact ⟨j, later, typed_receive_of_erased consumed⟩
  · intro i channel source first rest present visible
    have erasedPresent : (erased.states i).endpoint channel.receiver = some source :=
      (TypingContext.endpoint_erasePayloads _ _).trans present
    obtain ⟨j, later, ⟨label, sorts⟩, received⟩ := live.input i channel source first.erasePayloads
      (rest.map Alternative.erasePayloads) erasedPresent ⟨_, visible, rfl⟩
    obtain ⟨payload, fired⟩ := typed_receive_of_erased received
    exact ⟨j, later, (label, payload), fired⟩

end Mpst.Scoped.Async.Association
