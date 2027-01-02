import Mpst.Scoped.Async.Association.Context.Congruence
import Mpst.Scoped.Graph.ObservationMap

namespace Mpst.Scoped.Local

variable {Role Label SortName Control : Type}

/-- Adjoin a terminated control to an observer. The original controls
retain all their alternatives and each continuation stays present. -/
def Observe.withEnd (observe : Observe Role Label SortName Control) : Observe Role Label SortName (Option Control)
  | none, head => head = .end
  | some state, head => ∃ original, observe state original ∧ original.map some = head

theorem Observe.withEnd_translates (observe : Observe Role Label SortName Control) :
    observe.Translates observe.withEnd some :=
  fun _ _ => Iff.rfl

theorem Observe.withEnd_functional {observe : Observe Role Label SortName Control} (functional : observe.Functional) :
    observe.withEnd.Functional := by
  rintro (state | state) _ _ first second
  · exact first.trans second.symm
  · obtain ⟨_, seen, rfl⟩ := first
    obtain ⟨_, other, rfl⟩ := second
    exact congrArg (Head.map some) (functional seen other)

theorem ObservedStep.before_withEnd {observe : Observe Role Label SortName Control}
    {direction peer label sorts source target}
    (moved : ObservedStep observe.withEnd direction peer label sorts source target) :
    ∃ before after, source = some before ∧ target = some after ∧
      ObservedStep observe direction peer label sorts before after := by
  cases source with
  | none =>
    obtain ⟨_, seen, step⟩ := moved
    change _ = (Head.end : Head Role Label SortName (Option Control)) at seen
    rw [seen] at step
    cases step
  | some before =>
    obtain ⟨after, step, rfl⟩ := observe.withEnd_translates.step_before moved
    exact ⟨before, after, rfl, rfl, step⟩

theorem Observe.input_before_withEnd {observe : Observe Role Label SortName Control}
    {source peer first rest} (seen : observe.withEnd source (.choice .receive peer first rest)) :
    ∃ original originalFirst originalRest, source = some original ∧
      observe original (.choice .receive peer originalFirst originalRest) ∧
      (originalFirst :: originalRest).map (Alternative.map some) = first :: rest := by
  cases source with
  | none => cases (show Head.choice .receive peer first rest = Head.end from seen)
  | some original =>
    obtain ⟨head, observes, mapped⟩ := seen
    cases head with
    | «end» => cases mapped
    | choice direction other oldFirst oldRest =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Head.choice.inj mapped
      exact ⟨original, oldFirst, oldRest, rfl, observes, rfl⟩

end Mpst.Scoped.Local

namespace Mpst.Scoped.Async.Association

open Local (Observe Alternative Head ObservedStep)

variable {n : Nat} {Label SortName Control : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Control}

local notation "Context" => TypingContext n Label SortName Control
local notation "Completed" => TypingContext n Label SortName (Option Control)
local notation "Fifo" => FifoEvent n Label SortName

/-- Fill every missing role with an idle control and its empty sender
queue. Keep the sender queues of all present roles verbatim. -/
def TypingContext.complete (context : Context) : Completed :=
  fun role => some (context.queues role, context.endpoint role)

@[simp] theorem TypingContext.complete_endpoint (context : Context) (role : Fin n) :
    context.complete.endpoint role = some (context.endpoint role) := rfl

@[simp] theorem TypingContext.complete_queues (context : Context) :
    context.complete.queues = context.queues := rfl

private def TypingContext.removeIdle (context : Completed) : Context :=
  fun role => (context role).bind fun entry => entry.2.map fun control => (entry.1, control)

@[simp] private theorem TypingContext.removeIdle_complete (context : Context) :
    context.complete.removeIdle = context := by
  funext role
  cases h : context role <;> simp [TypingContext.complete, TypingContext.removeIdle, TypingContext.endpoint, TypingContext.queues, h]

private theorem TypingContext.complete_removeIdle {context : Completed}
    (total : ∀ role, (context role).isSome)
    (idle : ∀ role, context.endpoint role = some none → context.queues role = []) :
    context.removeIdle.complete = context := by
  funext role
  cases seen : context role with
  | none => simpa [seen] using total role
  | some entry =>
    obtain ⟨queue, control⟩ := entry
    cases control with
    | none =>
      have empty := idle role (by simp [TypingContext.endpoint, seen])
      simpa [TypingContext.removeIdle, TypingContext.complete, TypingContext.endpoint, TypingContext.queues, seen]
        using congrArg (fun q => (q, (none : Option Control))) empty.symm
    | some state => simp [TypingContext.removeIdle, TypingContext.complete, TypingContext.endpoint, TypingContext.queues, seen]

private theorem TypingContext.queues_eq_nil_of_omitted {context : Context} {role : Fin n}
    (omitted : context.endpoint role = none) : context.queues role = [] := by
  cases h : context role <;> simp_all [TypingContext.endpoint, TypingContext.queues]

/-- Completing missing roles preserves context transitions. -/
theorem ContextStep.complete {before after : Context} {event : Fifo}
    (moved : ContextStep subsort observe event before after) :
    ContextStep subsort observe.withEnd event before.complete after.complete := by
  constructor
  · obtain ⟨first, last, source, target, step⟩ := moved.endpoints
    exact ⟨some first, some last, by simp [source], by simp [target], observe.withEnd_translates.step step⟩
  · intro role other
    simp [moved.unchanged role other]
  · obtain ⟨payloads, accepts, queues⟩ := moved.queued
    refine ⟨payloads, ?_, by simpa using queues⟩
    cases side : event.direction
    · simpa only [side] using accepts
    · rw [side] at accepts
      exact ⟨rfl, accepts.2⟩

private theorem completion_sender_present {before : Context} {after : Completed} {event : Fifo}
    (moved : ContextStep subsort observe.withEnd event before.complete after)
    {source : Control} (first : before.endpoint event.subject = some source) :
    (before event.channel.sender).isSome := by
  cases side : event.direction with
  | send =>
    have present := congrArg Option.isSome first
    simpa [TypingContext.endpoint, Cfsm.Event.subject, side] using present
  | receive =>
    obtain ⟨_, _, _, ready⟩ := moved.receive_fifo subsort observe.withEnd side
    rw [TypingContext.complete_queues] at ready
    cases found : before event.channel.sender with
    | some _ => rfl
    | none =>
      have absent : before.endpoint event.channel.sender = none := by simp [TypingContext.endpoint, found]
      have empty := TypingContext.queues_eq_nil_of_omitted absent
      simp [SenderQueues.fifos, empty, messagesFor] at ready

/-- A step of a completed context uses only present endpoints and leaves
omitted roles idle with empty queues, so it lifts to the partial context. -/
theorem ContextStep.before_completion {before : Context} {completedAfter : Completed} {event : Fifo}
    (moved : ContextStep subsort observe.withEnd event before.complete completedAfter) :
    ∃ after, ContextStep subsort observe event before after ∧ after.complete = completedAfter := by
  obtain ⟨_, _, present, next, action⟩ := moved.endpoints
  obtain ⟨source, target, rfl, rfl, step⟩ := action.before_withEnd
  have first := Option.some.inj present
  have sender := completion_sender_present moved first
  obtain ⟨payloads, accepts, queues⟩ := moved.queued
  rw [TypingContext.complete_queues] at queues
  have total (role : Fin n) : (completedAfter role).isSome := by
    rw [← moved.same_domain subsort observe.withEnd role]
    rfl
  have idle (role : Fin n) (missing : completedAfter.endpoint role = some none) :
      completedAfter.queues role = [] := by
    have inactive : role ≠ event.subject := by
      intro equal
      subst role
      rw [next] at missing
      cases missing
    have absent : before.endpoint role = none :=
      Option.some.inj ((moved.unchanged role inactive).symm.trans missing)
    have noSender : role ≠ event.channel.sender := by
      intro equal
      subst role
      have impossible : (before event.channel.sender).isSome = false := by
        simpa [TypingContext.endpoint] using congrArg Option.isSome absent
      simp [sender] at impossible
    have empty := TypingContext.queues_eq_nil_of_omitted absent
    have unchanged : QueueCongruent (completedAfter.queues role) (before.queues role) := by
      cases side : event.direction
      · simpa only [ite_eq_right noSender] using SenderQueues.send_append queues side role
      · simpa only [ite_eq_right noSender] using SenderQueues.receive_dequeueFor queues side role
    exact unchanged.eq_nil empty
  let after := completedAfter.removeIdle
  have equation : after.complete = completedAfter := TypingContext.complete_removeIdle total idle
  rw [← equation, TypingContext.complete_endpoint] at next
  refine ⟨after, ⟨⟨source, target, first, Option.some.inj next, step⟩, ?_, ?_⟩, equation⟩
  · intro role other
    have same := moved.unchanged role other
    rw [← equation] at same
    exact Option.some.inj same
  · rw [← equation, TypingContext.complete_queues] at queues
    refine ⟨payloads, ?_, queues⟩
    cases side : event.direction
    · simpa only [side] using accepts
    · rw [side] at accepts
      exact ⟨sender, accepts.2⟩

private theorem ContextStep.complete_iff {before after : Context} {event : Fifo} :
    ContextStep subsort observe.withEnd event before.complete after.complete ↔ ContextStep subsort observe event before after := by
  constructor
  · intro moved
    obtain ⟨original, step, same⟩ := moved.before_completion
    have equality : original = after := by simpa using congrArg TypingContext.removeIdle same
    exact equality ▸ step
  · exact ContextStep.complete

private theorem complete_run {before after : Context} {trace}
    (run : Run (ContextStep subsort observe) trace before after) :
    Run (ContextStep subsort observe.withEnd) trace before.complete after.complete := by
  induction run with
  | empty => exact .empty
  | cons moved _ ih => exact .cons moved.complete ih

private theorem run_before_completion {before : Context} {after : Completed} {trace}
    (run : Run (ContextStep subsort observe.withEnd) trace before.complete after) :
    ∃ original, Run (ContextStep subsort observe) trace before original ∧ original.complete = after := by
  generalize starts : before.complete = initial at run
  induction run generalizing before with
  | empty => exact ⟨before, .empty, starts⟩
  | cons moved _ ih =>
    obtain ⟨residual, step, reached⟩ := (starts.symm ▸ moved).before_completion
    obtain ⟨original, finishes, same⟩ := ih reached
    exact ⟨original, .cons step finishes, same⟩

/-- Adding terminated controls for omitted roles preserves and reflects safety. -/
theorem ContextSafe.complete_iff {before : Context} :
    ContextSafe (subsort := subsort) (observe := observe.withEnd) before.complete ↔
      ContextSafe (subsort := subsort) (observe := observe) before := by
  constructor
  · intro safe trace after run channel source first rest label payload tail present seen queued
    have exposed : observe.withEnd (some source)
        (.choice .receive channel.sender (first.map some) (rest.map (Alternative.map some))) :=
      observe.withEnd_translates.observe seen
    obtain ⟨mapped, offered, same, accepts⟩ := safe (complete_run run)
      (by simp [present]) exposed (by simpa using queued)
    change mapped ∈ (first :: rest).map (Alternative.map some) at offered
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp offered
    exact ⟨original, member, same, accepts⟩
  · intro safe trace after run channel source first rest label payload tail present exposed queued
    obtain ⟨original, walked, rfl⟩ := run_before_completion run
    obtain ⟨original, oldFirst, oldRest, rfl, seen, menu⟩ := observe.input_before_withEnd exposed
    obtain ⟨alt, offered, same, accepts⟩ := safe walked (Option.some.inj present) seen (by simpa using queued)
    exact ⟨alt.map some, menu ▸ List.mem_map_of_mem offered, same, accepts⟩

/-- Completing all cuts keeps the events of a maximal execution. -/
def _root_.Mpst.Cfsm.Execution.completeContext (run : Cfsm.Execution (ContextStep subsort observe)) :
    Cfsm.Execution (ContextStep subsort observe.withEnd) where
  states i := (run.states i).complete
  events := run.events
  follows i := by
    have moved := run.follows i
    cases side : run.events i with
    | none =>
      rw [side] at moved
      exact ⟨congrArg TypingContext.complete moved.1, fun event _ enabled =>
        let ⟨_, step, _⟩ := enabled.before_completion
        moved.2 event _ step⟩
    | some event => exact (Cfsm.Execution.event_step side).complete

private theorem complete_context_fair {run : Cfsm.Execution (ContextStep subsort observe)}
    (fair : run.Fair) : run.completeContext.Fair := by
  intro i event after enabled
  obtain ⟨next, step, _⟩ := enabled.before_completion
  exact fair i event next step

private theorem execution_before_completion
    (run : Cfsm.Execution (ContextStep subsort observe.withEnd)) {before : Context}
    (starts : run.states 0 = before.complete) :
    ∃ original : Cfsm.Execution (ContextStep subsort observe),
      original.states 0 = before ∧ original.events = run.events ∧
        (∀ i, (original.states i).complete = run.states i) ∧ (run.Fair → original.Fair) := by
  have completeAt (i : Nat) : (run.states i).removeIdle.complete = run.states i := by
    induction i with
    | zero => rw [starts, TypingContext.removeIdle_complete]
    | succ i ih =>
      have moved := run.follows i
      cases emits : run.events i with
      | none =>
        rw [emits] at moved
        exact moved.1.symm ▸ ih
      | some event =>
        rw [emits, ← ih] at moved
        obtain ⟨original, _, same⟩ := ContextStep.before_completion moved
        rw [← same, TypingContext.removeIdle_complete]
  let original : Cfsm.Execution (ContextStep subsort observe) :=
    ⟨fun i => (run.states i).removeIdle, run.events, by
      intro i
      have moved := run.follows i
      cases emits : run.events i with
      | none =>
        rw [emits] at moved
        refine ⟨congrArg TypingContext.removeIdle moved.1, ?_⟩
        intro event after enabled
        exact moved.2 event after.complete (completeAt i ▸ enabled.complete)
      | some event =>
        rw [emits, ← completeAt i, ← completeAt (i + 1)] at moved
        exact ContextStep.complete_iff.mp moved⟩
  refine ⟨original, by simp [original, starts], rfl, completeAt, ?_⟩
  intro fair i event after enabled
  exact fair i event after.complete (completeAt i ▸ enabled.complete)

/-- Completing a partial context preserves and reflects both fair-liveness
obligations, including at a finite stopped execution. -/
theorem ContextLive.complete_iff {before : Context} :
    ContextLive (subsort := subsort) (observe := observe.withEnd) before.complete ↔
      ContextLive (subsort := subsort) (observe := observe) before := by
  constructor
  · intro live run starts fair
    have progress := live run.completeContext (congrArg TypingContext.complete starts) (complete_context_fair fair)
    constructor
    · intro i channel label sorts rest queued
      exact progress.queued i channel label sorts rest queued
    · intro i channel source first rest present seen
      exact progress.input i channel (some source) (first.map some) (rest.map (Alternative.map some))
        (by simpa [Cfsm.Execution.completeContext] using congrArg some present)
        (observe.withEnd_translates.observe seen)
  · intro live run starts fair
    obtain ⟨original, begins, events, states, fairPartial⟩ := execution_before_completion run starts
    have progress := live original begins (fairPartial fair)
    constructor
    · intro i channel label sorts rest queued
      rw [← states i, TypingContext.complete_queues] at queued
      simpa only [events] using progress.queued i channel label sorts rest queued
    · intro i channel source first rest present seen
      obtain ⟨original, oldFirst, oldRest, rfl, exposed, _⟩ := observe.input_before_withEnd seen
      rw [← states i, TypingContext.complete_endpoint] at present
      simpa only [events] using progress.input i channel original oldFirst oldRest (Option.some.inj present) exposed

/-- The completed controls paired with the original per-channel FIFOs. -/
def TypingContext.completeConfiguration (context : Context) :
    Configuration n Label SortName (Option Control) :=
  ⟨context.endpoint, context.queues.fifos⟩

private theorem completion_congruent_configuration (context : Context) (valid : context.queues.Valid) :
    ContextCongruent context.complete (TypingContext.ofConfiguration context.completeConfiguration) := by
  refine ⟨rfl, (SenderQueues.fifos_eq_iff valid (SenderQueues.ofFifos_valid context.queues.fifos)).mp ?_⟩
  exact (SenderQueues.fifos_ofFifos context.queues.fifos).symm

/-- The canonical total FIFO representation has the original safety property. -/
theorem ContextSafe.completeConfiguration_iff {context : Context} (valid : context.queues.Valid) :
    ContextSafe (subsort := subsort) (observe := observe.withEnd) (TypingContext.ofConfiguration context.completeConfiguration) ↔
      ContextSafe (subsort := subsort) (observe := observe) context :=
  ((ContextSafe.congruent_iff (completion_congruent_configuration context valid)).symm.trans ContextSafe.complete_iff)

/-- The canonical total FIFO representation has the original fair-liveness property. -/
theorem ContextLive.completeConfiguration_iff {context : Context} (valid : context.queues.Valid) :
    ContextLive (subsort := subsort) (observe := observe.withEnd) (TypingContext.ofConfiguration context.completeConfiguration) ↔
      ContextLive (subsort := subsort) (observe := observe) context :=
  ((ContextLive.congruent_iff (completion_congruent_configuration context valid)).symm.trans ContextLive.complete_iff)

end Mpst.Scoped.Async.Association
