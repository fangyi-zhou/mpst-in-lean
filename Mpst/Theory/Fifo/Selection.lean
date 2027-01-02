import Mpst.Theory.Fifo.Liveness

namespace Mpst.Cfsm.Execution

variable {n : Nat} {Message State : Type} {step : Event n Message → State → State → Prop}

private def Selected (execution : Execution step) (test : Event n Message → Prop) (index : Nat) : Prop :=
  ∃ event, execution.events index = some event ∧ test event

private theorem exists_least_selected (execution : Execution step) (test : Event n Message → Prop)
    (start : Nat) (found : ∃ index, start ≤ index ∧ Selected execution test index) :
    ∃ index, start ≤ index ∧ Selected execution test index ∧
      ∀ earlier, start ≤ earlier → earlier < index → ¬ Selected execution test earlier := by
  obtain ⟨bound, later, selected⟩ := found
  obtain ⟨index, fromStart, _, picked, earliest⟩ :=
    exists_first_index (holds := Selected execution test) (bound := bound)
      ⟨bound, later, Nat.le_refl _, selected⟩
  exact ⟨index, fromStart, picked, earliest⟩

/-- Select the first scheduled event satisfying a predicate, starting at
the given time. This also works when there are no more such events. -/
noncomputable def nextSelected (execution : Execution step) (test : Event n Message → Prop)
    (start : Nat) : Option (Nat × Event n Message) := by
  classical
  exact if found : ∃ index, start ≤ index ∧ Selected execution test index then
    let index := (exists_least_selected execution test start found).choose
    let emitted := (exists_least_selected execution test start found).choose_spec.2.1.choose
    some (index, emitted)
  else none

theorem nextSelected_spec {execution : Execution step} {test : Event n Message → Prop}
    {start index : Nat} {event : Event n Message}
    (found : execution.nextSelected test start = some (index, event)) :
    start ≤ index ∧ execution.events index = some event ∧ test event ∧
      ∀ earlier, start ≤ earlier → earlier < index → ∀ other, execution.events earlier = some other → ¬ test other := by
  classical
  unfold nextSelected at found
  split at found
  · rename_i available
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    have first := (exists_least_selected execution test start available).choose_spec
    have emitted := first.2.1.choose_spec
    exact ⟨first.1, emitted.1, emitted.2,
      fun earlier afterStart beforeEvent other dispatched satisfies =>
        first.2.2 earlier afterStart beforeEvent ⟨other, dispatched, satisfies⟩⟩
  · cases found

theorem nextSelected_none_iff (execution : Execution step) (test : Event n Message → Prop) (start : Nat) :
    execution.nextSelected test start = none ↔
      ∀ index, start ≤ index → ∀ event, execution.events index = some event → ¬ test event := by
  classical
  unfold nextSelected
  split
  · rename_i available
    obtain ⟨index, fromStart, event, delivered, passes⟩ := available
    constructor
    · intro impossible
      cases impossible
    · intro absent
      exact (absent index fromStart event delivered passes).elim
  · rename_i unavailable
    exact ⟨fun _ index fromStart event delivered passes =>
        unavailable ⟨index, fromStart, event, delivered, passes⟩, fun _ => rfl⟩

theorem event_step {execution : Execution step} {index : Nat} {event : Event n Message}
    (scheduled : execution.events index = some event) :
    step event (execution.states index) (execution.states (index + 1)) := by
  simpa only [ExecutionStep, scheduled] using execution.follows index

end Mpst.Cfsm.Execution
