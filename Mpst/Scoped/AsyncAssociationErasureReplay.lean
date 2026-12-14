import Mpst.Scoped.AsyncAssociationContextErasure
import Mpst.Scoped.AsyncAssociationQueueLiveness

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "Context" => TypingContext n Label SortName Endpoint
local notation "ErasedContext" => TypingContext n Label Unit Endpoint
local notation "Fifo" => FifoEvent n Label SortName
local notation "ErasedFifo" => FifoEvent n Label Unit

/-- An erased context has the same endpoint states and FIFO labels.
Sender-queue representations may differ by interleaving recipients. -/
structure ErasureCorrespondence (typed : Context) (erased : ErasedContext) : Prop where
  endpoints : typed.erasePayloads.endpoint = erased.endpoint
  queues : typed.erasePayloads.queues.fifos = erased.queues.fifos

theorem ErasureCorrespondence.refl (context : Context) :
    ErasureCorrespondence context context.erasePayloads := ⟨rfl, rfl⟩

private theorem ContextStep.enabled_after_erasure
    {before after : Context} {erased : ErasedContext} {event : Fifo}
    (moved : ContextStep subsort observe event before after) (same : ErasureCorrespondence before erased) :
    ∃ residual, ContextStep Eq observe.erasePayloads (eraseEventPayloads event) erased residual := by
  exact moved.erasePayloads.enabled_with_narrower_queues (subsort := Eq)
    (fun first second => first.trans second) same.endpoints.symm (queueSubtype_eq_iff.mpr same.queues.symm)

/-- In a safe context with deterministic labels, realizing an erased
step preserves its exact endpoint and FIFO successor, modulo erasure. -/
theorem ContextStep.lift_erased
    (functional : observe.Functional)
    {before : Context} {erased erasedAfter : ErasedContext} {event : ErasedFifo}
    (same : ErasureCorrespondence before erased)
    (unique : ∀ {source head}, before.endpoint event.subject = some source → observe source head →
      (head.alternatives.map Alternative.label).Nodup)
    (safe : ContextSafe (subsort := subsort) (observe := observe) before)
    (moved : ContextStep Eq observe.erasePayloads event erased erasedAfter) :
    ∃ actual after, eraseEventPayloads actual = event ∧
      ContextStep subsort observe actual before after ∧ ErasureCorrespondence after erasedAfter := by
  obtain ⟨_, canonicalStep⟩ := moved.enabled_with_narrower_queues (subsort := Eq)
    (fun first second => first.trans second) same.endpoints (queueSubtype_eq_iff.mpr same.queues)
  obtain ⟨actual, after, seen, typedStep⟩ := canonicalStep.enabled_before_erasure safe
  have erasedStep : ContextStep Eq observe.erasePayloads event before.erasePayloads after.erasePayloads :=
    seen ▸ typedStep.erasePayloads
  have uniqueErased {source head} (present : before.erasePayloads.endpoint event.subject = some source)
      (seen : observe.erasePayloads source head) : (head.alternatives.map Alternative.label).Nodup := by
    obtain ⟨_, observed, rfl⟩ := seen
    rw [Local.Head.erasePayloads_labels]
    exact unique (by simpa only [TypingContext.endpoint_erasePayloads] using present) observed
  have endpoints := ContextStep.equal_endpoints_after (observe.erasePayloads_functional functional)
    same.endpoints uniqueErased erasedStep moved
  have ofTyped := erasedStep.fifo_step_eq
  rw [same.queues] at ofTyped
  exact ⟨actual, after, seen, typedStep, endpoints, ofTyped.unique moved.fifo_step_eq⟩

private structure TypedCut (erased : ErasedContext) where
  context : Context
  linked : ErasureCorrespondence context erased
  safe : ContextSafe (subsort := subsort) (observe := observe) context

/-- A maximal erased execution of a safe context can be lifted one slot
at a time to the same control and FIFO-label execution at typed payloads. -/
theorem lift_erased_execution
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (erased : Cfsm.Execution (ContextStep Eq observe.erasePayloads)) {before : Context}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (linked : ErasureCorrespondence before (erased.states 0))
    (safe : ContextSafe (subsort := subsort) (observe := observe) before) :
    ∃ typed : Cfsm.Execution (ContextStep subsort observe),
      typed.states 0 = before ∧ (∀ i, (typed.events i).map eraseEventPayloads = erased.events i) ∧
      (∀ i, ErasureCorrespondence (typed.states i) (erased.states i)) ∧
      (∀ i {role source head}, (typed.states i).endpoint role = some source → observe source head →
        (head.alternatives.map Alternative.label).Nodup) := by
  classical
  have observes (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  let Cut (i : Nat) :=
    { cut : TypedCut (subsort := subsort) (observe := observe) (erased.states i) //
      ∀ {role source}, cut.context.endpoint role = some source → valid source }
  let Aligned (i : Nat) (now : Cut i) (next : Cut (i + 1) × Option Fifo) : Prop :=
    Cfsm.ExecutionStep (ContextStep subsort observe) next.2 now.val.context next.1.val.context ∧
    next.2.map eraseEventPayloads = erased.events i
  have validLabels (i : Nat) (now : Cut i) {role source head}
      (present : now.val.context.endpoint role = some source) (seen : observe source head) :
      (head.alternatives.map Alternative.label).Nodup := by
    obtain ⟨_, observed, labels, _⟩ := progress source (now.property present)
    exact functional observed seen ▸ labels
  have advance (i : Nat) (now : Cut i) : ∃ step, Aligned i now step := by
    cases emits : erased.events i with
    | none =>
      have stopped := erased.follows i
      rw [emits] at stopped
      let after : Cut (i + 1) := ⟨⟨now.val.context, stopped.1.symm ▸ now.val.linked, now.val.safe⟩, @now.property⟩
      refine ⟨(after, none), ⟨rfl, ?_⟩, emits.symm⟩
      intro event next moved
      obtain ⟨residual, step⟩ := moved.enabled_after_erasure now.val.linked
      exact stopped.2 _ residual step
    | some erasedEvent =>
      obtain ⟨event, residual, seen, moved, linked⟩ :=
        ContextStep.lift_erased functional now.val.linked (validLabels i now) now.val.safe
          (Cfsm.Execution.event_step emits)
      have safeAfter : ContextSafe (subsort := subsort) (observe := observe) residual :=
        fun trace => now.val.safe (.cons moved trace)
      let after : Cut (i + 1) :=
        ⟨⟨residual, linked, safeAfter⟩, fun {_ _} present =>
          moved.valid_endpoints functional observes now.property present⟩
      exact ⟨(after, some event), moved, (congrArg some seen).trans emits.symm⟩
  let cuts : (i : Nat) → Cut i :=
    Nat.rec ⟨⟨before, linked, safe⟩, @initial⟩ (fun i cut => (advance i cut).choose.1)
  let steps (i : Nat) := (advance i (cuts i)).choose
  have aligned (i : Nat) : Aligned i (cuts i) (steps i) := (advance i (cuts i)).choose_spec
  let typed : Cfsm.Execution (ContextStep subsort observe) :=
    ⟨fun i => (cuts i).val.context, fun i => (steps i).2, fun i => (aligned i).1⟩
  exact ⟨typed, rfl, fun i => (aligned i).2, fun i => (cuts i).val.linked,
    fun i {_ _ _} => validLabels i (cuts i)⟩

private theorem first_subject_serves_receive
    (functional : observe.Functional)
    {typed : Cfsm.Execution (ContextStep subsort observe)}
    (safe : ContextSafe (subsort := subsort) (observe := observe) (typed.states 0))
    {start : Nat} {event : Fifo} {next : Context}
    (unique : ∀ {source head}, (typed.states start).endpoint event.subject = some source → observe source head →
      (head.alternatives.map Alternative.label).Nodup)
    (enabled : ContextStep subsort observe event (typed.states start) next) (receiving : event.direction = .receive)
    {later : Nat} {performed : Fifo} (waited : start ≤ later)
    (emitted : typed.events later = some performed) (subject : performed.subject = event.subject) :
    ∃ i, start ≤ i ∧ ∃ action, typed.events i = some action ∧ action.Serves event := by
  let acts i := ∃ action, typed.events i = some action ∧ action.subject = event.subject
  obtain ⟨i, fromStart, _, ⟨action, fired, subject⟩, earlier⟩ :=
    Cfsm.exists_first_index (holds := acts) (bound := later) ⟨later, waited, Nat.le_refl _, performed, emitted, subject⟩
  have sameEndpoint := typed.component_eq_of_idle (fun state => state.endpoint event.subject)
    (fun action => action.subject = event.subject)
    (fun step different => step.unchanged event.subject (Ne.symm different)) fromStart
    (fun j fromStart before action emitted same => earlier j fromStart before ⟨action, emitted, same⟩)
  obtain ⟨source, _, present, _, head, seen, chosen⟩ := enabled.endpoints
  obtain ⟨original, _, presentAfter, _, otherHead, otherSeen, otherChosen⟩ :=
    (Cfsm.Execution.event_step fired).endpoints
  rw [subject, sameEndpoint] at presentAfter
  obtain rfl := Option.some.inj (presentAfter.symm.trans present)
  rw [functional otherSeen seen] at otherChosen
  cases head with
  | «end» => cases chosen
  | choice direction peer first rest =>
    let ready : Local.Async.Action (Fin n) Label SortName :=
      ⟨event.direction, Async.peer event, event.message.1, event.message.2⟩
    let actual : Local.Async.Action (Fin n) Label SortName :=
      ⟨action.direction, Async.peer action, action.message.1, action.message.2⟩
    obtain ⟨d₁, p₁, firstMember⟩ := Local.Head.Step.in_choice (event := ready) chosen
    obtain ⟨d₂, p₂, nextMember⟩ := Local.Head.Step.in_choice (event := actual) otherChosen
    have sameDirection : action.direction = event.direction := d₂.trans d₁.symm
    have samePeer : Async.peer action = Async.peer event := p₂.trans p₁.symm
    have sameKey := Cfsm.Event.key_of_subject_peer sameDirection subject samePeer
    have onChannel : action.channel = event.channel := (Prod.mk.inj sameKey).2
    let view := typed.eraseContextPayloads safe
    obtain ⟨payload, _, _, queued⟩ := enabled.receive_fifo subsort observe receiving
    have beforeQueue : (view.states start).queues.fifos event.channel =
        (event.message.1, []) :: ((next.queues.fifos event.channel).map eraseMessagePayload) := by
      change (typed.states start).erasePayloads.queues.fifos event.channel = _
      rw [TypingContext.fifo_erasePayloads, queued]
      rfl
    have tracks {action before after} (step : ContextStep Eq observe.erasePayloads action before after) :
        Cfsm.QueueStep action before.queues.fifos after.queues.fifos := step.fifo_step_eq
    have noReceive (j : Nat) (waited : start ≤ j) (before : j < i)
        (message : Label × List Unit) : view.events j ≠ some ⟨.receive, event.channel, message⟩ := by
      intro receives
      obtain ⟨actual, fired, agrees⟩ := Option.map_eq_some_iff.mp receives
      have actsAs : actual.subject = event.subject := by
        have readySubject : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, receiving]
        exact (congrArg Cfsm.Event.subject agrees).trans readySubject.symm
      exact earlier j waited before ⟨actual, fired, actsAs⟩
    obtain ⟨_, stillQueued⟩ := view.retain_head_through (fun context => context.queues.fifos)
      tracks beforeQueue fromStart noReceive
    have erasedFired : view.events i = some (eraseEventPayloads action) := by
      change (typed.events i).map eraseEventPayloads = _
      rw [fired]
      rfl
    have performed := (Cfsm.Execution.event_step erasedFired).fifo_step_eq.1
    have atHead : (view.states i).queues.fifos event.channel =
        (action.message.1, []) :: (view.states (i + 1)).queues.fifos event.channel := by
      simpa only [eraseEventPayloads, eraseMessagePayload, sameDirection, receiving, onChannel] using performed
    have sameLabel : event.message.1 = action.message.1 := congrArg (Prod.fst : Label × List Unit → Label) (List.cons.inj (stillQueued.symm.trans atHead)).1
    have sameBranch := Alternative.eq_of_label (unique present seen) nextMember firstMember sameLabel.symm
    have samePayload : action.message.2 = event.message.2 := congrArg Alternative.sorts sameBranch
    exact ⟨i, fromStart, action, fired, sameDirection, onChannel, fun _ => Prod.ext sameLabel.symm samePayload⟩

/-- Fairness of the erased execution implies fairness of its typed replay.
For a receive, the receiver's first action consumes the enabled FIFO head
using the original branch's accepting payload. -/
theorem fair_of_erasure_replay
    (functional : observe.Functional)
    {typed : Cfsm.Execution (ContextStep subsort observe)}
    {erased : Cfsm.Execution (ContextStep Eq observe.erasePayloads)}
    (safe : ContextSafe (subsort := subsort) (observe := observe) (typed.states 0))
    (events : ∀ i, (typed.events i).map eraseEventPayloads = erased.events i)
    (linked : ∀ i, ErasureCorrespondence (typed.states i) (erased.states i))
    (unique : ∀ i {role source head}, (typed.states i).endpoint role = some source → observe source head →
        (head.alternatives.map Alternative.label).Nodup)
    (fair : erased.Fair) : typed.Fair := by
  intro i event next enabled
  obtain ⟨erasedNext, exposed⟩ := enabled.enabled_after_erasure (linked i)
  obtain ⟨j, later, erasedEvent, emitted, serves⟩ := fair i _ erasedNext exposed
  obtain ⟨actual, fired, same⟩ := Option.map_eq_some_iff.mp ((events j).trans emitted)
  have sameDirection : actual.direction = event.direction := (congrArg Cfsm.Event.direction same).trans serves.1
  have sameChannel : actual.channel = event.channel := (congrArg Cfsm.Event.channel same).trans serves.2.1
  cases direction : event.direction with
  | send =>
    exact ⟨j, later, actual, fired, sameDirection, sameChannel, fun receives => Direction.noConfusion (receives.symm.trans direction)⟩
  | receive =>
    have sameSubject : actual.subject = event.subject := by simp [Cfsm.Event.subject, sameDirection, sameChannel]
    exact first_subject_serves_receive functional safe (unique i) enabled direction later fired sameSubject

/-- Erasing a safe live reference preserves fair liveness when its
endpoint observations are label-deterministic. -/
theorem ContextLive.erasePayloads
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before : Context}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (safe : ContextSafe (subsort := subsort) (observe := observe) before)
    (live : ContextLive (subsort := subsort) (observe := observe) before) :
    ContextLive (subsort := Eq) (observe := observe.erasePayloads) before.erasePayloads := by
  intro erased starts fair
  obtain ⟨typed, begins, events, linked, unique⟩ :=
    lift_erased_execution functional progress erased initial
      (starts.symm ▸ ErasureCorrespondence.refl before) safe
  have safeAtStart : ContextSafe (subsort := subsort) (observe := observe) (typed.states 0) := begins.symm ▸ safe
  have liveTyped := live typed begins (fair_of_erasure_replay functional safeAtStart events linked unique fair)
  constructor
  · intro i channel label sorts rest queued
    have mapped : (typed.states i).erasePayloads.queues.fifos channel = (label, sorts) :: rest :=
      (congrFun (linked i).queues channel).trans queued
    obtain ⟨payload, tail, queuedTyped⟩ := TypingContext.fifo_head_before_erasure mapped
    obtain ⟨j, later, actual, consumed⟩ := liveTyped.queued i channel label payload tail queuedTyped
    exact ⟨j, later, [], (events j).symm.trans (by rw [consumed]; rfl)⟩
  · intro i channel source first rest present visible
    have sourceHere : (typed.states i).endpoint channel.receiver = some source :=
      (TypingContext.endpoint_erasePayloads _ _).symm.trans ((congrFun (linked i).endpoints _).trans present)
    obtain ⟨original, seen, exposed⟩ := visible
    cases original with
    | «end» => cases exposed
    | choice direction peer firstTyped restTyped =>
      obtain ⟨rfl, rfl, _, _⟩ := Local.Head.choice.inj exposed
      obtain ⟨j, later, ⟨name, _⟩, received⟩ := liveTyped.input i channel source firstTyped restTyped sourceHere seen
      exact ⟨j, later, (name, []), (events j).symm.trans (by rw [received]; rfl)⟩

end Mpst.Scoped.Async.Association
