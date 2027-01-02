import Mpst.Scoped.Async.Association.Liveness.Definition
import Mpst.Scoped.Async.Association.Context.Properties
import Mpst.Scoped.Graph.ObservationMap

namespace Mpst.Scoped.Async.Association

open Local (Observe Alternative Head)

variable {n : Nat} {Label SortName A B : Type}
variable {subsort : SortName → SortName → Prop}
variable {source : Observe (Fin n) Label SortName A} {target : Observe (Fin n) Label SortName B}

local notation "Source" => TypingContext n Label SortName A
local notation "Target" => TypingContext n Label SortName B

/-- Translate endpoint states while leaving sender queues and the domain unchanged. -/
def TypingContext.mapEndpoints (translate : A → B) (context : Source) : Target :=
  fun role => (context role).map fun entry => (entry.1, translate entry.2)

@[simp] theorem TypingContext.mapEndpoints_endpoint (translate : A → B) (context : Source) (role : Fin n) :
    (context.mapEndpoints translate).endpoint role = (context.endpoint role).map translate := by
  cases h : context role <;> simp [TypingContext.endpoint, TypingContext.mapEndpoints, h]

@[simp] theorem TypingContext.mapEndpoints_queues (translate : A → B) (context : Source) :
    (context.mapEndpoints translate).queues = context.queues := by
  funext role
  cases h : context role <;> simp [TypingContext.queues, TypingContext.mapEndpoints, h]

@[simp] theorem TypingContext.mapEndpoints_isSome (translate : A → B) (context : Source) (role : Fin n) :
    (context.mapEndpoints translate role).isSome = (context role).isSome := Option.isSome_map

private theorem ContextStep.mapEndpoints {translate : A → B} (translation : source.Translates target translate)
    {before after : Source} {event} (moved : ContextStep subsort source event before after) :
    ContextStep subsort target event (before.mapEndpoints translate) (after.mapEndpoints translate) := by
  constructor
  · obtain ⟨a, b, present, next, step⟩ := moved.endpoints
    exact ⟨translate a, translate b, by simp [present], by simp [next], translation.step step⟩
  · intro role away
    simp [moved.unchanged role away]
  · obtain ⟨payloads, accepts, queues⟩ := moved.queued
    refine ⟨payloads, ?_, by simpa using queues⟩
    cases decision : event.direction <;> simpa [decision] using accepts

private theorem ContextStep.before_mapEndpoints {translate : A → B} (translation : source.Translates target translate)
    {before : Source} {after : Target} {event}
    (moved : ContextStep subsort target event (before.mapEndpoints translate) after) :
    ∃ residual, ContextStep subsort source event before residual ∧ residual.mapEndpoints translate = after := by
  obtain ⟨_, _, mappedPresent, nextPresent, step⟩ := moved.endpoints
  rw [TypingContext.mapEndpoints_endpoint] at mappedPresent
  obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp mappedPresent
  obtain ⟨b, localStep, rfl⟩ := translation.step_before step
  let endpoints role := if role = event.subject then some b else before.endpoint role
  let residual : Source := fun role => (endpoints role).map fun endpoint => (after.queues role, endpoint)
  have places (role : Fin n) : (endpoints role).map translate = after.endpoint role := by
    by_cases active : role = event.subject
    · subst role
      simpa only [endpoints, ite_eq_left rfl, Option.map_some] using nextPresent.symm
    · rw [moved.unchanged role active, TypingContext.mapEndpoints_endpoint, show endpoints role = _ from ite_eq_right active]
  have mapped : residual.mapEndpoints translate = after := by
    funext role
    have place := places role
    cases h : endpoints role <;> cases entry : after role <;>
      simp_all [TypingContext.endpoint, TypingContext.queues, TypingContext.mapEndpoints, residual]
  have endpoints_eq (role : Fin n) : residual.endpoint role = endpoints role := by
    change ((endpoints role).map _).map Prod.snd = _
    cases h : endpoints role <;> rfl
  refine ⟨residual, ⟨⟨a, b, found, ?_, localStep⟩, ?_, ?_⟩, mapped⟩
  · simp [endpoints_eq, endpoints]
  · intro role away
    simp [endpoints_eq, endpoints, away]
  · obtain ⟨payloads, accepts, queues⟩ := moved.queued
    have queueEq : residual.queues = after.queues :=
      (TypingContext.mapEndpoints_queues _ _).symm.trans (congrArg TypingContext.queues mapped)
    refine ⟨payloads, ?_, by simpa only [TypingContext.mapEndpoints_queues, queueEq] using queues⟩
    cases decision : event.direction <;> simpa [decision] using accepts

private theorem run_before_translation {translate : A → B} (translation : source.Translates target translate)
    {before : Source} {after : Target} {trace}
    (run : Run (ContextStep subsort target) trace (before.mapEndpoints translate) after) :
    ∃ residual, Run (ContextStep subsort source) trace before residual ∧ residual.mapEndpoints translate = after := by
  generalize starts : before.mapEndpoints translate = initial at run
  induction run generalizing before with
  | empty => exact ⟨before, .empty, starts⟩
  | cons moved _ ih =>
    obtain ⟨next, step, reached⟩ := ContextStep.before_mapEndpoints translation (starts.symm ▸ moved)
    obtain ⟨residual, finishes, same⟩ := ih reached
    exact ⟨residual, .cons step finishes, same⟩

/-- Translating controls preserves safety when it preserves and reflects
observations with exactly the translated continuations. -/
theorem ContextSafe.mapEndpoints {translate : A → B} (translation : source.Translates target translate)
    {before : Source} (safe : ContextSafe (subsort := subsort) (observe := source) before) :
    ContextSafe (subsort := subsort) (observe := target) (before.mapEndpoints translate) := by
  intro trace after run channel endpoint first rest label payload tail present seen queued
  obtain ⟨residual, lifted, rfl⟩ := run_before_translation translation run
  rw [TypingContext.mapEndpoints_endpoint] at present
  obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp present
  obtain ⟨head, exposed, equal⟩ := (translation original _).mp seen
  cases head with
  | «end» => cases equal
  | choice direction other oldFirst oldRest =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Head.choice.inj equal
    obtain ⟨alt, offered, same, accepts⟩ := safe lifted found exposed (by simpa using queued)
    exact ⟨alt.map translate, List.mem_map_of_mem offered, same, accepts⟩

private theorem translate_execution {translate : A → B} (translation : source.Translates target translate)
    (run : Cfsm.Execution (ContextStep subsort source)) :
    ∃ mapped : Cfsm.Execution (ContextStep subsort target),
      mapped.states = (fun i => (run.states i).mapEndpoints translate) ∧ mapped.events = run.events ∧
      (run.Fair → mapped.Fair) := by
  let mapped : Cfsm.Execution (ContextStep subsort target) :=
    ⟨fun i => (run.states i).mapEndpoints translate, run.events, by
      intro i
      have moved := run.follows i
      cases emits : run.events i with
      | none =>
        rw [emits] at moved
        exact ⟨congrArg (TypingContext.mapEndpoints translate) moved.1, fun event _ enabled =>
          let ⟨residual, action, _⟩ := enabled.before_mapEndpoints translation
          moved.2 event residual action⟩
      | some event => exact (Cfsm.Execution.event_step emits).mapEndpoints translation⟩
  refine ⟨mapped, rfl, rfl, ?_⟩
  intro fair i event after enabled
  obtain ⟨residual, lifted, _⟩ := enabled.before_mapEndpoints translation
  exact fair i event residual lifted

private theorem execution_before_translation {translate : A → B} (translation : source.Translates target translate)
    (run : Cfsm.Execution (ContextStep subsort target)) {before : Source}
    (starts : before.mapEndpoints translate = run.states 0) :
    ∃ lifted : Cfsm.Execution (ContextStep subsort source), lifted.states 0 = before ∧ lifted.events = run.events ∧
      (∀ i, (lifted.states i).mapEndpoints translate = run.states i) ∧ (run.Fair → lifted.Fair) := by
  classical
  let Cut (i : Nat) := {context : Source // context.mapEndpoints translate = run.states i}
  have advance (i : Nat) (now : Cut i) :
      ∃ after : Cut (i + 1), Cfsm.ExecutionStep (ContextStep subsort source) (run.events i) now.val after.val := by
    have moved := run.follows i
    rw [← now.property] at moved
    cases emits : run.events i with
    | none =>
      rw [emits] at moved
      exact ⟨⟨now.val, moved.1.symm⟩, rfl, fun event _ step =>
        moved.2 event _ (step.mapEndpoints translation)⟩
    | some event =>
      rw [emits] at moved
      obtain ⟨after, lifted, mapped⟩ := ContextStep.before_mapEndpoints translation moved
      exact ⟨⟨after, mapped⟩, lifted⟩
  let cuts : (i : Nat) → Cut i :=
    Nat.rec ⟨before, starts⟩ (fun i now => (advance i now).choose)
  let lifted : Cfsm.Execution (ContextStep subsort source) :=
    ⟨fun i => (cuts i).val, run.events, fun i => (advance i (cuts i)).choose_spec⟩
  refine ⟨lifted, rfl, rfl, fun i => (cuts i).property, ?_⟩
  intro fair i event after enabled
  have mapped := ContextStep.mapEndpoints translation enabled
  rw [(cuts i).property] at mapped
  exact fair i event _ mapped

/-- Translating endpoint states preserves and reflects fair liveness when
the observation of each image is exactly the image of an observation. -/
theorem ContextLive.mapEndpoints_iff [DecidableEq Label] {translate : A → B}
    (translation : source.Translates target translate) {before : Source} :
    ContextLive (subsort := subsort) (observe := target) (before.mapEndpoints translate) ↔
      ContextLive (subsort := subsort) (observe := source) before := by
  constructor
  · intro live run starts fair
    obtain ⟨mapped, states, events, fairMapped⟩ := translate_execution translation run
    have begins : mapped.states 0 = before.mapEndpoints translate := by rw [states]; exact congrArg _ starts
    have progress := live mapped begins (fairMapped fair)
    constructor
    · intro i channel label sorts rest queued
      have queue := progress.queued i channel label sorts rest (by simpa [states] using queued)
      simpa only [events] using queue
    · intro i channel endpoint first rest present seen
      have endpointHere : (mapped.states i).endpoint channel.receiver = some (translate endpoint) := by
        simp [states, present]
      have input := progress.input i channel _ (first.map translate) (rest.map (Alternative.map translate))
        endpointHere (translation.observe seen)
      simpa only [events] using input
  · intro live run starts fair
    obtain ⟨lifted, begins, events, mapped, fairLifted⟩ := execution_before_translation translation run starts.symm
    have progress := live lifted begins (fairLifted fair)
    constructor
    · intro i channel label sorts rest queued
      have queue := progress.queued i channel label sorts rest (by simpa [← mapped i] using queued)
      simpa only [events] using queue
    · intro i channel endpoint first rest present seen
      rw [← mapped i, TypingContext.mapEndpoints_endpoint] at present
      obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp present
      obtain ⟨head, seen, equal⟩ := (translation original _).mp seen
      cases head with
      | «end» => cases equal
      | choice direction peer first rest =>
        obtain ⟨rfl, rfl, _, _⟩ := Head.choice.inj equal
        have input := progress.input i channel original first rest found seen
        simpa only [events] using input

end Mpst.Scoped.Async.Association
