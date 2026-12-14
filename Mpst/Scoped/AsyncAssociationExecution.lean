import Mpst.Scoped.AsyncAssociationSoundness
import Mpst.Theory.FifoExecutionPrefix

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (Tree)

variable {n : Nat} {Label SortName Endpoint : Type}

local notation "R" => State (Fin n) Label SortName 0
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifo" => FifoEvent n Label SortName
local notation "Fifos" => Cfsm.Queues n (Label × List SortName)
local notation "T" => Tree (Fin n) Label SortName

/-- View journal global steps in the event format of FIFO executions. -/
abbrev GlobalFifoStep (subsort : SortName → SortName → Prop) (event : Fifo) (before after : R) : Prop :=
  SubsortedStep subsort (Event.ofCfsm event) before after

private def FifoChanges (event : Option Fifo) (before after : Fifos) : Prop :=
  match event with
  | none => after = before
  | some action => Cfsm.QueueStep action before after

/-- A context execution and its slotwise global replay. The global events
carry the projected queue operations even when the context accepts a
wider receive payload. -/
structure ExecutionCorrespondence [DecidableEq Label] (subsort : SortName → SortName → Prop)
    (observe : Observe (Fin n) Label SortName Endpoint)
    (localRun : Cfsm.Execution (ContextStep subsort observe))
    (globalRun : Cfsm.Execution (GlobalFifoStep subsort)) where
  queues : Nat → Fifos
  projected : ∀ i, QueueProjection (globalRun.states i) (queues i)
  associated : ∀ i, AssociatedContext subsort observe Tree.observes (globalRun.states i) (localRun.states i)
  distinct : ∀ i, (globalRun.states i).distinctLabels
  balanced : ∀ i, BalancedWith (PayloadSubsort subsort) (globalRun.states i)
  comparable : ∀ i, Option.Rel (EventSubtype subsort) (localRun.events i) (globalRun.events i)
  queued : ∀ i, FifoChanges (globalRun.events i) (queues i) (queues (i + 1))

variable [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

private structure ReplayCut (invariant : R → Context → Prop) (context : Context) where
  state : R
  fifo : Fifos
  projected : QueueProjection state fifo
  associated : AssociatedContext subsort observe Tree.observes state context
  distinct : state.distinctLabels
  balanced : BalancedWith (PayloadSubsort subsort) state
  holds : invariant state context

/-- Replay a maximal context execution while carrying a relation
preserved by the chosen matching steps. -/
theorem AssociatedContext.replay_execution_with
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (invariant : R → Context → Prop)
    (matchStep : ∀ {global : R} {before after : Context} {event : Fifo} {queues : Fifos},
      (∀ {role source}, before.endpoint role = some source → valid source) →
      AssociatedContext subsort observe Tree.observes global before →
      invariant global before → ContextStep subsort observe event before after →
      global.distinctLabels → BalancedWith (PayloadSubsort subsort) global → QueueProjection global queues →
      ∃ globalEvent next, SubsortedStep subsort globalEvent global next ∧
        EventSubtype subsort event globalEvent.toCfsm ∧
        AssociatedContext subsort observe Tree.observes next after ∧ invariant next after)
    {global : R} {queues : Fifos} (localRun : Cfsm.Execution (ContextStep subsort observe))
    (initial : ∀ {role source}, (localRun.states 0).endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global (localRun.states 0))
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projection : QueueProjection global queues) (atStart : invariant global (localRun.states 0)) :
    ∃ globalRun, globalRun.states 0 = global ∧
      (∀ i, invariant (globalRun.states i) (localRun.states i)) ∧
      ∃ replay : ExecutionCorrespondence subsort observe localRun globalRun, replay.queues 0 = queues := by
  classical
  have observeValid (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  have validAt (i : Nat) : ∀ {role state}, (localRun.states i).endpoint role = some state → valid state := by
    induction i with
    | zero => exact initial
    | succ i previous =>
      have localStep := localRun.follows i
      cases emits : localRun.events i with
      | none =>
        rw [emits] at localStep
        rw [localStep.1]
        exact fun {_ _} present => previous present
      | some event =>
        have moved := Cfsm.Execution.event_step emits
        exact fun {_ _} present => moved.valid_endpoints functional observeValid previous present
  let Cut (i : Nat) := ReplayCut (subsort := subsort) (observe := observe) invariant (localRun.states i)
  let Aligned (i : Nat) (now : Cut i) (next : Cut (i + 1) × Option Fifo) : Prop :=
    Cfsm.ExecutionStep (GlobalFifoStep subsort) next.2 now.state next.1.state ∧
    Option.Rel (EventSubtype subsort) (localRun.events i) next.2 ∧ FifoChanges next.2 now.fifo next.1.fifo
  have advance (i : Nat) (now : Cut i) : ∃ step, Aligned i now step := by
    cases emits : localRun.events i with
    | none =>
      have stopped := localRun.follows i
      rw [emits] at stopped
      have stillAssociated : AssociatedContext subsort observe Tree.observes now.state (localRun.states (i + 1)) :=
        stopped.1.symm ▸ now.associated
      let next : Cut (i + 1) :=
        ⟨now.state, now.fifo, now.projected, stillAssociated, now.distinct, now.balanced, stopped.1.symm ▸ now.holds⟩
      refine ⟨(next, none), ⟨rfl, ?_⟩, emits.symm ▸ .none, rfl⟩
      intro event after moved
      obtain ⟨action, residual, step⟩ := now.associated.has_step reflexive transitive functional observeValid
        (validAt i) moved now.balanced now.projected
      exact stopped.2 action residual step
    | some localEvent =>
      obtain ⟨event, residual, moved, compared, stillAssociated, holds⟩ :=
        matchStep (validAt i) now.associated now.holds (Cfsm.Execution.event_step emits)
        now.distinct now.balanced now.projected
      obtain ⟨nextFifo, queued, projects⟩ := step_projects_queues moved now.projected
      let next : Cut (i + 1) :=
        ⟨residual, nextFifo, projects, stillAssociated, moved.preserves_distinctLabels now.distinct,
          BalancedWith.step now.balanced moved, holds⟩
      exact ⟨(next, some event.toCfsm), by simpa only [Cfsm.ExecutionStep, GlobalFifoStep, Event.ofCfsm_toCfsm] using moved,
        emits.symm ▸ .some compared, queued⟩
  let cuts : (i : Nat) → Cut i :=
    Nat.rec ⟨global, queues, projection, associated, distinct, balanced, atStart⟩
      (fun i cut => (advance i cut).choose.1)
  let steps (i : Nat) := (advance i (cuts i)).choose
  have comparisons (i : Nat) : Aligned i (cuts i) (steps i) := (advance i (cuts i)).choose_spec
  let globalRun : Cfsm.Execution (GlobalFifoStep subsort) :=
    ⟨fun i => (cuts i).state, fun i => (steps i).2, fun i => (comparisons i).1⟩
  exact ⟨globalRun, rfl, fun i => (cuts i).holds,
    ⟨fun i => (cuts i).fifo, fun i => (cuts i).projected, fun i => (cuts i).associated,
      fun i => (cuts i).distinct, fun i => (cuts i).balanced, fun i => (comparisons i).2.1, fun i => (comparisons i).2.2⟩, rfl⟩

/-- Any maximal context execution replays as one maximal global
execution, with association and queue projection at every cut.
A stopped local slot is also stopped in the global semantics. -/
theorem AssociatedContext.replay_execution
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {queues : Fifos} (localRun : Cfsm.Execution (ContextStep subsort observe))
    (initial : ∀ {role source}, (localRun.states 0).endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global (localRun.states 0))
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projection : QueueProjection global queues) :
    ∃ globalRun, globalRun.states 0 = global ∧
      ∃ replay : ExecutionCorrespondence subsort observe localRun globalRun, replay.queues 0 = queues := by
  have choose {source : R} {before after : Context} {event : Fifo} {queues : Fifos}
      (ready : ∀ {role state}, before.endpoint role = some state → valid state)
      (related : AssociatedContext subsort observe Tree.observes source before) (_ : True)
      (step : ContextStep subsort observe event before after) (distinct : source.distinctLabels)
      (balanced : BalancedWith (PayloadSubsort subsort) source) (fifo : QueueProjection source queues) :
      ∃ globalEvent next, SubsortedStep subsort globalEvent source next ∧
        EventSubtype subsort event globalEvent.toCfsm ∧
        AssociatedContext subsort observe Tree.observes next after ∧ True := by
    obtain ⟨globalEvent, next, matched, compared, relatedAfter⟩ :=
      related.complete reflexive transitive functional progress ready step distinct balanced fifo
    exact ⟨globalEvent, next, matched, compared, relatedAfter, trivial⟩
  obtain ⟨globalRun, starts, _, replay⟩ := AssociatedContext.replay_execution_with reflexive transitive functional progress
    (fun _ _ => True) choose localRun initial associated distinct balanced projection trivial
  exact ⟨globalRun, starts, replay⟩

/-- A global event in the replay is at the same slot as its comparable
context event. -/
theorem ExecutionCorrespondence.local_event
    {localRun : Cfsm.Execution (ContextStep subsort observe)}
    {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}
    (replay : ExecutionCorrespondence subsort observe localRun globalRun)
    {i : Nat} {event : Fifo} (emitted : globalRun.events i = some event) :
    ∃ actual, localRun.events i = some actual ∧ EventSubtype subsort actual event := by
  have pair := replay.comparable i
  rw [emitted] at pair
  generalize fires : localRun.events i = observed at pair
  cases pair with
  | some comparison => exact ⟨_, rfl, comparison⟩

/-- Each context event is matched by a comparable global event in
the same execution slot. -/
theorem ExecutionCorrespondence.global_event
    {localRun : Cfsm.Execution (ContextStep subsort observe)}
    {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}
    (replay : ExecutionCorrespondence subsort observe localRun globalRun)
    {i : Nat} {event : Fifo} (emitted : localRun.events i = some event) :
    ∃ actual, globalRun.events i = some actual ∧ EventSubtype subsort event actual := by
  have pair := replay.comparable i
  rw [emitted] at pair
  generalize fires : globalRun.events i = observed at pair
  cases pair with
  | some comparison => exact ⟨_, rfl, comparison⟩

/-- Pair the replay states with their projected FIFOs to use the existing
queue execution lemmas. -/
def ExecutionCorrespondence.withFifos
    {localRun : Cfsm.Execution (ContextStep subsort observe)}
    {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) :
    Cfsm.Execution (fun event (before after : R × Fifos) =>
      GlobalFifoStep subsort event before.1 after.1 ∧ Cfsm.QueueStep event before.2 after.2) where
  states i := (globalRun.states i, replay.queues i)
  events := globalRun.events
  follows i := by
    have moves := globalRun.follows i
    have queues := replay.queued i
    cases emits : globalRun.events i with
    | none =>
      rw [emits] at moves queues
      exact ⟨Prod.ext moves.1 queues, fun event next attempt => moves.2 event next.1 attempt.1⟩
    | some event =>
      rw [emits] at moves queues
      exact ⟨moves, queues⟩

end Mpst.Scoped.Async.Association
