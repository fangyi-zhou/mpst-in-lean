import Mpst.Theory.Fifo.Liveness

namespace Mpst.Cfsm

/-- Applying a payload map preserves the append and consumption operations
of a FIFO step. -/
theorem QueueStep.map_messages {n : Nat} {M N : Type} (map : M → N)
    {event : Event n M} {before after : Queues n M} (move : QueueStep event before after) :
    QueueStep ⟨event.direction, event.channel, map event.message⟩
      (fun channel => (before channel).map map) (fun channel => (after channel).map map) := by
  refine ⟨?_, fun channel other => congrArg (List.map map) (move.2 channel other)⟩
  have active := move.1
  cases direction : event.direction <;> simp only [direction] at active <;>
    simpa [direction] using congrArg (List.map map) active

end Mpst.Cfsm

namespace Mpst.Cfsm.Execution

variable {n : Nat} {A B M N : Type}
variable {source : Event n M → A → A → Prop} {target : Event n N → B → B → Prop}

/-- Lift a maximal execution through a simulation. A stopped source
has a stopped target when enabled target steps have a source witness. -/
theorem simulate (run : Execution source) (map : Event n M → Event n N) (related : A → B → Prop)
    (forward : ∀ {event before after other}, source event before after → related before other →
      ∃ next, target (map event) other next ∧ related after next)
    (enabled : ∀ {before other event next}, related before other → target event other next →
      ∃ ready after, source ready before after)
    {initial : B} (valid : related (run.states 0) initial) :
    ∃ lifted : Execution target, lifted.states 0 = initial ∧
      (∀ i, lifted.events i = (run.events i).map map) ∧ ∀ i, related (run.states i) (lifted.states i) := by
  let Residual i := {other : B // related (run.states i) other}
  have advance (i : Nat) (state : Residual i) : ∃ next : Residual (i + 1),
      ExecutionStep target ((run.events i).map map) state.val next.val := by
    have actual := run.follows i
    cases fired : run.events i with
    | none =>
      simp only [ExecutionStep, fired] at actual
      refine ⟨⟨state.val, actual.1.symm ▸ state.property⟩, rfl, ?_⟩
      intro event next move
      obtain ⟨ready, after, step⟩ := enabled state.property move
      exact actual.2 ready after step
    | some event =>
      simp only [ExecutionStep, fired] at actual
      obtain ⟨other, move, valid⟩ := forward actual state.property
      exact ⟨⟨other, valid⟩, move⟩
  let states : ∀ i, Residual i := Nat.rec ⟨initial, valid⟩ (fun i state => (advance i state).choose)
  let lifted : Execution target :=
    ⟨fun i => (states i).val, fun i => (run.events i).map map, fun i => (advance i (states i)).choose_spec⟩
  exact ⟨lifted, rfl, fun _ => rfl, fun i => (states i).property⟩

theorem _root_.Mpst.Cfsm.Event.Serves.trans {first middle last : Event n M}
    (left : first.Serves middle) (right : middle.Serves last) : first.Serves last := by
  refine ⟨left.1.trans right.1, left.2.1.trans right.2.1, ?_⟩
  intro receives
  exact (left.2.2 (right.1.trans receives)).trans (right.2.2 receives)

/-- A simulation preserves fairness when each enabled target action can
be served on the source, and erasing a service preserves that request. -/
theorem Fair.simulate {run : Execution source} {lifted : Execution target}
    {map : Event n M → Event n N} {related : A → B → Prop}
    (fair : run.Fair)
    (events : ∀ i, lifted.events i = (run.events i).map map)
    (states : ∀ i, related (run.states i) (lifted.states i))
    (enabled : ∀ {before other event next}, related before other → target event other next →
      ∃ ready after, source ready before after ∧ (map ready).Serves event)
    (preserves : ∀ {later ready}, later.Serves ready → (map later).Serves (map ready)) :
    lifted.Fair := by
  intro index requested next available
  obtain ⟨ready, after, possible, serves⟩ := enabled (states index) available
  obtain ⟨later, delayed, event, fired, fairMove⟩ := fair index ready after possible
  refine ⟨later, delayed, map event, ?_, (preserves fairMove).trans serves⟩
  rw [events, fired]
  rfl

end Mpst.Cfsm.Execution
