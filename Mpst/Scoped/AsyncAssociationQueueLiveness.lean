import Mpst.Scoped.AsyncAssociationContextProperties
import Mpst.Scoped.AsyncAssociationLiveness

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifo" => FifoEvent n Label SortName
local notation "Msg" => Label × List SortName
local notation "Fifos" => Cfsm.Queues n Msg

private theorem QueueSubtype.wider_head {before reference : Fifos} {channel : Cfsm.Channel n}
    (compared : QueueSubtype subsort before reference)
    {label : Label} {sorts : List SortName} {rest : List Msg}
    (queued : before channel = (label, sorts) :: rest) :
    ∃ payload remaining, reference channel = (label, payload) :: remaining ∧ PayloadSubsort subsort sorts payload := by
  have fifo := compared channel
  rw [queued] at fifo
  generalize contents : reference channel = messages at fifo
  cases fifo with
  | @cons _ message _ rest head _ =>
    have name : message = (label, message.2) := Prod.ext head.1.symm rfl
    exact ⟨message.2, rest, congrArg (· :: rest) name, head.2⟩

private theorem QueueSubtype.narrower_head {before reference : Fifos} {channel : Cfsm.Channel n}
    (compared : QueueSubtype subsort before reference)
    {label : Label} {sorts : List SortName} {rest : List Msg}
    (queued : reference channel = (label, sorts) :: rest) :
    ∃ payload remaining, before channel = (label, payload) :: remaining ∧ PayloadSubsort subsort payload sorts := by
  have fifo := compared channel
  rw [queued] at fifo
  generalize contents : before channel = messages at fifo
  cases fifo with
  | @cons message _ rest _ head _ =>
    have name : message = (label, message.2) := Prod.ext head.1 rfl
    exact ⟨message.2, rest, congrArg (· :: rest) name, head.2⟩

private theorem related_queue_steps
    (reflexive : ∀ sort, subsort sort sort)
    {before after reference next : Context} {event : Fifo}
    (compared : QueueSubtype subsort before.queues.fifos reference.queues.fifos)
    (left : ContextStep subsort observe event before after) (right : ContextStep subsort observe event reference next) :
    QueueSubtype subsort after.queues.fifos next.queues.fifos := by
  obtain ⟨actual, sameLeft, leftQueue⟩ := left.queued
  obtain ⟨wider, sameRight, rightQueue⟩ := right.queued
  have leftFifo := SenderQueues.step_to_fifos leftQueue
  have rightFifo := SenderQueues.step_to_fifos rightQueue
  intro channel
  by_cases onChannel : channel = event.channel
  · subst channel
    cases direction : event.direction with
    | send =>
      have first : after.queues.fifos event.channel = before.queues.fifos event.channel ++ [event.message] := by
        simpa [direction, show actual = event.message.2 from by simpa [direction] using sameLeft] using leftFifo.1
      have second : next.queues.fifos event.channel = reference.queues.fifos event.channel ++ [event.message] := by
        simpa [direction, show wider = event.message.2 from by simpa [direction] using sameRight] using rightFifo.1
      rw [first, second]
      exact (compared _).append (.cons ⟨rfl, ListRelated.refl reflexive _⟩ .nil)
    | receive =>
      have first : before.queues.fifos event.channel = (event.message.1, actual) :: after.queues.fifos event.channel := by
        simpa [direction] using leftFifo.1
      have second : reference.queues.fifos event.channel = (event.message.1, wider) :: next.queues.fifos event.channel := by
        simpa [direction] using rightFifo.1
      have related := compared event.channel
      rw [first, second] at related
      cases related with
      | cons _ rest => exact rest
  · rw [leftFifo.2 channel onChannel, rightFifo.2 channel onChannel]
    exact compared channel

private theorem sender_present_of_endpoints {before reference : Context} {role : Fin n}
    (same : before.endpoint = reference.endpoint) :
    (before role).isSome = (reference role).isSome := by
  simpa only [TypingContext.endpoint, Option.isSome_map] using
    congrArg (fun endpoint => (endpoint role).isSome) same

/-- An enabled action stays enabled when only the initial FIFO payloads
are narrowed. Its event and accepting payload are unchanged. -/
theorem ContextStep.enabled_with_narrower_queues
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {before reference after : Context} {event : Fifo}
    (same : before.endpoint = reference.endpoint)
    (compared : QueueSubtype subsort before.queues.fifos reference.queues.fifos)
    (moved : ContextStep subsort observe event reference after) :
    ∃ residual, ContextStep subsort observe event before residual := by
  obtain ⟨source, next, present, _, action⟩ := moved.endpoints
  rw [← same] at present
  obtain ⟨direction, channel, label, sorts⟩ := event
  cases direction with
  | send => exact ContextStep.send_of_endpoint present action
  | receive =>
    obtain ⟨payload, senderPresent, accepted, queued⟩ := moved.receive_fifo subsort observe rfl
    obtain ⟨narrower, _, fifo, related⟩ := QueueSubtype.narrower_head compared queued
    exact ContextStep.receive_of_endpoint present action
      ((sender_present_of_endpoints same).trans senderPresent)
      (ListRelated.trans (related := subsort) transitive related accepted) fifo

private theorem equal_endpoints_after
    (functional : observe.Functional)
    {before after reference next : Context} {event : Fifo}
    (same : before.endpoint = reference.endpoint)
    (unique : ∀ {source head}, before.endpoint event.subject = some source → observe source head →
      (head.alternatives.map Alternative.label).Nodup)
    (left : ContextStep subsort observe event before after) (right : ContextStep subsort observe event reference next) :
    after.endpoint = next.endpoint := by
  funext role
  by_cases acts : role = event.subject
  · subst role
    obtain ⟨source, target, first, last, head, seen, chosen⟩ := left.endpoints
    obtain ⟨otherSource, otherTarget, otherFirst, otherLast, otherHead, otherSeen, otherChosen⟩ := right.endpoints
    rw [← same] at otherFirst
    obtain rfl := Option.some.inj (first.symm.trans otherFirst)
    rw [functional otherSeen seen] at otherChosen
    have sameNext := chosen.deterministic (unique first seen) otherChosen
    rw [last, otherLast, sameNext]
  · rw [left.unchanged role acts, right.unchanged role acts, same]

private theorem widen_step
    (reflexive : ∀ sort, subsort sort sort)
    (functional : observe.Functional)
    {before after reference : Context} {event : Fifo}
    (same : before.endpoint = reference.endpoint)
    (unique : ∀ {source head}, before.endpoint event.subject = some source → observe source head →
      (head.alternatives.map Alternative.label).Nodup)
    (compared : QueueSubtype subsort before.queues.fifos reference.queues.fifos)
    (safe : ContextSafe (subsort := subsort) (observe := observe) reference)
    (moved : ContextStep subsort observe event before after) :
    ∃ next, ContextStep subsort observe event reference next ∧
      after.endpoint = next.endpoint ∧ QueueSubtype subsort after.queues.fifos next.queues.fifos := by
  have lift : ∃ next, ContextStep subsort observe event reference next := by
    obtain ⟨source, next, present, _, head, seen, chosen⟩ := moved.endpoints
    have atReference := congrFun same event.subject ▸ present
    obtain ⟨direction, channel, label, sorts⟩ := event
    cases direction with
    | send => exact ContextStep.send_of_endpoint atReference ⟨head, seen, chosen⟩
    | receive =>
      obtain ⟨payload, senderPresent, _, queued⟩ := moved.receive_fifo subsort observe rfl
      obtain ⟨wider, _, fifo, _⟩ := QueueSubtype.wider_head compared queued
      cases chosen with
      | choose member =>
        obtain ⟨alt, offered, sameLabel, accepted⟩ := safe .empty atReference seen fifo
        have equal := Alternative.eq_of_label (unique present seen) offered member sameLabel.symm
        have fits : PayloadSubsort subsort wider sorts := by simpa [equal] using accepted
        exact ContextStep.receive_of_endpoint atReference ⟨_, seen, .choose member⟩
          ((sender_present_of_endpoints same).symm.trans senderPresent) fits fifo
  obtain ⟨next, step⟩ := lift
  exact ⟨next, step, equal_endpoints_after functional same unique moved step, related_queue_steps reflexive compared moved step⟩

private structure QueueReplayCut (localContext : Context) where
  context : Context
  endpoints : localContext.endpoint = context.endpoint
  queues : QueueSubtype subsort localContext.queues.fifos context.queues.fifos
  safe : ContextSafe (subsort := subsort) (observe := observe) context

/-- An execution with narrowed initial FIFO payloads replays with the
original payloads and the same events. Reachable safety at the original
payloads supplies the accepting receive branches. -/
theorem replay_with_wider_queues
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (localRun : Cfsm.Execution (ContextStep subsort observe)) {reference : Context}
    (initial : ∀ {role source}, (localRun.states 0).endpoint role = some source → valid source)
    (endpoints : (localRun.states 0).endpoint = reference.endpoint)
    (queues : QueueSubtype subsort (localRun.states 0).queues.fifos reference.queues.fifos)
    (safe : ContextSafe (subsort := subsort) (observe := observe) reference) :
    ∃ replay : Cfsm.Execution (ContextStep subsort observe),
      replay.states 0 = reference ∧ replay.events = localRun.events ∧
      (∀ i, (localRun.states i).endpoint = (replay.states i).endpoint) ∧
      (∀ i, QueueSubtype subsort (localRun.states i).queues.fifos (replay.states i).queues.fifos) ∧
      (localRun.Fair → replay.Fair) := by
  classical
  have observes (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  have validAt (i : Nat) : ∀ {role source}, (localRun.states i).endpoint role = some source → valid source := by
    induction i with
    | zero => exact initial
    | succ i previous =>
      cases emitted : localRun.events i with
      | none =>
        have stopped := localRun.follows i
        rw [emitted] at stopped
        exact fun {_ _} present => previous (stopped.1 ▸ present)
      | some event => exact fun {_ _} present =>
          (Cfsm.Execution.event_step emitted).valid_endpoints functional observes previous present
  let Cut (i : Nat) := QueueReplayCut (subsort := subsort) (observe := observe) (localRun.states i)
  have advance (i : Nat) (now : Cut i) :
      ∃ next : Cut (i + 1), Cfsm.ExecutionStep (ContextStep subsort observe) (localRun.events i) now.context next.context := by
    cases emitted : localRun.events i with
    | none =>
      have stopped := localRun.follows i
      rw [emitted] at stopped
      let next : Cut (i + 1) := ⟨now.context, stopped.1.symm ▸ now.endpoints, stopped.1.symm ▸ now.queues, now.safe⟩
      refine ⟨next, rfl, ?_⟩
      intro event after moved
      obtain ⟨falseStep, locally⟩ := moved.enabled_with_narrower_queues (subsort := subsort) transitive now.endpoints now.queues
      exact stopped.2 event falseStep locally
    | some event =>
      have unique {source head} (present : (localRun.states i).endpoint event.subject = some source)
          (seen : observe source head) : (head.alternatives.map Alternative.label).Nodup := by
        obtain ⟨_, observed, labels, _⟩ := progress source (validAt i present)
        exact functional observed seen ▸ labels
      obtain ⟨residual, moved, endpointsAfter, queuesAfter⟩ := widen_step reflexive functional now.endpoints
        unique now.queues now.safe (Cfsm.Execution.event_step emitted)
      have safeAfter : ContextSafe (subsort := subsort) (observe := observe) residual :=
        fun trace => now.safe (.cons moved trace)
      exact ⟨⟨residual, endpointsAfter, queuesAfter, safeAfter⟩, moved⟩
  let cuts : (i : Nat) → Cut i :=
    Nat.rec ⟨reference, endpoints, queues, safe⟩ (fun i cut => (advance i cut).choose)
  let replay : Cfsm.Execution (ContextStep subsort observe) :=
    ⟨fun i => (cuts i).context, localRun.events, fun i => (advance i (cuts i)).choose_spec⟩
  refine ⟨replay, rfl, rfl, fun i => (cuts i).endpoints, fun i => (cuts i).queues, ?_⟩
  intro fair i event after moved
  obtain ⟨next, locally⟩ := moved.enabled_with_narrower_queues (subsort := subsort) transitive (cuts i).endpoints (cuts i).queues
  exact fair i event next locally

/-- Fair context liveness survives covariant narrowing of the initial FIFO
payloads, with the same endpoints. The live reference supplies safety
at its wider payload sorts. -/
theorem ContextLive.of_narrower_queues
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before reference : Context}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (endpoints : before.endpoint = reference.endpoint)
    (queues : QueueSubtype subsort before.queues.fifos reference.queues.fifos)
    (safe : ContextSafe (subsort := subsort) (observe := observe) reference)
    (live : ContextLive (subsort := subsort) (observe := observe) reference) :
    ContextLive (subsort := subsort) (observe := observe) before := by
  intro run starts fair
  rw [← starts] at initial endpoints queues
  obtain ⟨replay, begins, events, endpointsAt, queuesAt, fairReplay⟩ :=
    replay_with_wider_queues reflexive transitive functional progress run initial endpoints queues safe
  have liveReplay := live replay begins (fairReplay fair)
  constructor
  · intro i channel label sorts rest queued
    obtain ⟨wider, remaining, contents, _⟩ := QueueSubtype.wider_head (queuesAt i) queued
    simpa only [events] using liveReplay.queued i channel label wider remaining contents
  · intro i channel source first rest input seen
    rw [endpointsAt i] at input
    simpa only [events] using liveReplay.input i channel source first rest input seen

end Mpst.Scoped.Async.Association
