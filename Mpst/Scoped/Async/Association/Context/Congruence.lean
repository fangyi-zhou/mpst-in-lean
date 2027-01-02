import Mpst.Scoped.Async.Association.Context.Properties
import Mpst.Scoped.Async.Association.Liveness.Definition

namespace Mpst.Scoped.Async.Association

open Local (Observe)

variable {n : Nat} {Label SortName Control : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Control}

local notation "Context" => TypingContext n Label SortName Control
local notation "Step" => ContextStep subsort observe

/-- Two contexts agree on controls and on each recipient's FIFO. Sender
queues may order messages to different recipients differently. -/
structure ContextCongruent (first last : Context) : Prop where
  endpoints : first.endpoint = last.endpoint
  queues : ∀ sender, QueueCongruent (first.queues sender) (last.queues sender)

theorem ContextCongruent.refl (context : Context) : ContextCongruent context context :=
  ⟨rfl, fun _ => .refl⟩

theorem ContextCongruent.symm {first last : Context} (same : ContextCongruent first last) :
    ContextCongruent last first :=
  ⟨same.endpoints.symm, fun sender => (same.queues sender).symm⟩

theorem ContextCongruent.fifos {first last : Context} (same : ContextCongruent first last) :
    first.queues.fifos = last.queues.fifos :=
  funext fun channel => (same.queues channel.sender).messagesFor_eq channel.receiver

private theorem ContextCongruent.present {first last : Context} (same : ContextCongruent first last) (role : Fin n) :
    (first role).isSome = (last role).isSome := by
  have present := congrArg Option.isSome (congrFun same.endpoints role)
  simpa [TypingContext.endpoint] using present

theorem ContextStep.congruent {before after source target : Context} {event : FifoEvent n Label SortName}
    (moved : Step event before after) (first : ContextCongruent before source) (last : ContextCongruent after target) :
    Step event source target := by
  constructor
  · obtain ⟨control, next, starts, ends, step⟩ := moved.endpoints
    exact ⟨control, next, first.endpoints ▸ starts, last.endpoints ▸ ends, step⟩
  · intro role away
    simpa only [first.endpoints, last.endpoints] using moved.unchanged role away
  · obtain ⟨payloads, accepts, queues⟩ := moved.queued
    refine ⟨payloads, ?_, SenderQueues.step_congr queues first.queues last.queues⟩
    cases side : event.direction with
    | send => simpa only [side] using accepts
    | receive =>
      rw [side] at accepts
      exact ⟨first.present _ ▸ accepts.1, accepts.2⟩

private noncomputable def replaceContext (before after current : Context) : Context := by
  classical
  exact if current = before then after else current

@[simp] private theorem replaceContext_self (before after : Context) : replaceContext before after before = after := by
  simp [replaceContext]

private theorem replaceContext_congruent {before after : Context} (same : ContextCongruent before after)
    (current : Context) : ContextCongruent current (replaceContext before after current) := by
  classical
  by_cases equal : current = before
  · simpa [replaceContext, equal] using same
  · simp [replaceContext, equal, ContextCongruent.refl]

private theorem run_replace {before after final : Context} {trace}
    (same : ContextCongruent before after) (run : Run Step trace before final) :
    Run Step trace after (replaceContext before after final) := by
  let change := replaceContext before after
  have transport {start finish : Context} {actions} (walk : Run Step actions start finish) :
      Run Step actions (change start) (change finish) := by
    induction walk with
    | empty => exact .empty
    | cons moved _ ih =>
      exact .cons (moved.congruent (replaceContext_congruent same _) (replaceContext_congruent same _)) ih
  simpa [change] using transport run

private noncomputable def replaceStart (run : Cfsm.Execution Step)
    {after : Context} (same : ContextCongruent (run.states 0) after) : Cfsm.Execution Step where
  states i := replaceContext (run.states 0) after (run.states i)
  events := run.events
  follows i := by
    have moved := run.follows i
    have first := replaceContext_congruent same (run.states i)
    cases emits : run.events i with
    | none =>
      rw [emits] at moved
      exact ⟨congrArg (replaceContext (run.states 0) after) moved.1, fun event next active =>
        moved.2 event next (active.congruent first.symm (ContextCongruent.refl next))⟩
    | some event =>
      exact (Cfsm.Execution.event_step emits).congruent first (replaceContext_congruent same (run.states (i + 1)))

private theorem replaceStart_fair {run : Cfsm.Execution Step} {after : Context}
    (same : ContextCongruent (run.states 0) after) (fair : run.Fair) :
    (replaceStart run same).Fair := by
  intro i event next moved
  have first := (replaceContext_congruent same (run.states i)).symm
  exact fair i event next (moved.congruent first (ContextCongruent.refl next))

/-- Safety is invariant under commutation of messages for different recipients. -/
theorem ContextSafe.congruent_iff {before after : Context} (same : ContextCongruent before after) :
    ContextSafe (subsort := subsort) (observe := observe) before ↔ ContextSafe (subsort := subsort) (observe := observe) after := by
  suffices transfer : ∀ {source target}, ContextCongruent source target →
      ContextSafe (subsort := subsort) (observe := observe) target → ContextSafe (subsort := subsort) (observe := observe) source from
    ⟨transfer same.symm, transfer same⟩
  intro source target congruent safe trace final run channel control first rest label payload tail present seen queued
  have finalAgrees := replaceContext_congruent congruent final
  exact safe (run_replace congruent run) (finalAgrees.endpoints ▸ present) seen (finalAgrees.fifos ▸ queued)

/-- Both fair-liveness obligations are invariant under sender-queue commutation. -/
theorem ContextLive.congruent_iff {before after : Context} (same : ContextCongruent before after) :
    ContextLive (subsort := subsort) (observe := observe) before ↔ ContextLive (subsort := subsort) (observe := observe) after := by
  suffices transfer : ∀ {source target}, ContextCongruent source target →
      ContextLive (subsort := subsort) (observe := observe) target → ContextLive (subsort := subsort) (observe := observe) source from
    ⟨transfer same.symm, transfer same⟩
  intro source target congruent live run starts fair
  let aligned := replaceStart run (starts.symm ▸ congruent)
  have progress := live aligned (replaceContext_self _ _) (replaceStart_fair (starts.symm ▸ congruent) fair)
  have agrees (i : Nat) : ContextCongruent (run.states i) (aligned.states i) := replaceContext_congruent (starts.symm ▸ congruent) _
  constructor
  · intro i channel label sorts rest queued
    exact progress.queued i channel label sorts rest ((agrees i).fifos ▸ queued)
  · intro i channel control first rest present seen
    exact progress.input i channel control first rest ((agrees i).endpoints ▸ present) seen

end Mpst.Scoped.Async.Association
