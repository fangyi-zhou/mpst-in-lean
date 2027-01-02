import Mpst.Scoped.Async.Local

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}
variable {system : Cfsm.Network n (Label × List SortName)}

/-- A local type and an automaton state agree on each observable action and
have related residuals after the action. -/
structure EndpointBisimulation {role : Fin n} (machine : Cfsm.Machine n (Label × List SortName) role)
    where
  related : Endpoint n Label SortName → Fin machine.size → Prop
  forward : ∀ {event before after state}, event.subject = role →
    related before state → EndpointStep event before after →
    ∃ next, machine.Step event state next ∧ related after next
  reverse : ∀ {event before state next}, event.subject = role →
    related before state → machine.Step event state next →
    ∃ after, EndpointStep event before after ∧ related after next

abbrev Bisimulations (system : Cfsm.Network n (Label × List SortName)) :=
  (role : Fin n) → EndpointBisimulation (system role)

def Related (bisimulations : Bisimulations system) (source : Configuration n Label SortName)
    (machine : Cfsm.Configuration system) : Prop :=
  source.queues = machine.queues ∧
    ∀ role, (bisimulations role).related (source.endpoints role) (machine.controls role)

theorem step_to_machine {bisimulations : Bisimulations system}
    {event : FifoEvent n Label SortName} {before after : Configuration n Label SortName}
    {machine : Cfsm.Configuration system} (related : Related bisimulations before machine)
    (step : Configuration.step event before after) :
    ∃ next, Cfsm.Step event machine next ∧ Related bisimulations after next := by
  obtain ⟨move, idle, queued⟩ := step
  obtain ⟨state, transition, residual⟩ :=
    (bisimulations event.subject).forward rfl (related.2 event.subject) move
  let controls : Cfsm.Controls system := fun role =>
    if same : event.subject = role then same ▸ state else machine.controls role
  let next : Cfsm.Configuration system := ⟨controls, after.queues⟩
  refine ⟨next, ⟨⟨?_, ?_⟩, ?_⟩, rfl, ?_⟩
  · simpa [next, controls] using transition
  · intro role different
    simp [next, controls, Ne.symm different]
  · change Cfsm.QueueStep event machine.queues after.queues
    rw [← related.1]
    exact queued
  · intro role
    by_cases same : role = event.subject
    · subst role
      simpa [next, controls] using residual
    · simpa [next, controls, Ne.symm same, idle role same] using related.2 role

theorem step_to_local {bisimulations : Bisimulations system}
    {event : FifoEvent n Label SortName} {source : Configuration n Label SortName}
    {before after : Cfsm.Configuration system} (related : Related bisimulations source before)
    (step : Cfsm.Step event before after) :
    ∃ next, Configuration.step event source next ∧ Related bisimulations next after := by
  obtain ⟨⟨move, idle⟩, queued⟩ := step
  obtain ⟨endpoint, transition, residual⟩ :=
    (bisimulations event.subject).reverse rfl (related.2 event.subject) move
  let endpoints : Endpoints n Label SortName := fun role =>
    if role = event.subject then endpoint else source.endpoints role
  let next : Configuration n Label SortName := ⟨endpoints, after.queues⟩
  refine ⟨next, ⟨?_, ?_, ?_⟩, rfl, ?_⟩
  · simpa [next, endpoints] using transition
  · intro role different
    simp [next, endpoints, different]
  · change Cfsm.QueueStep event source.queues after.queues
    rw [related.1]
    exact queued
  · intro role
    by_cases same : role = event.subject
    · subst role
      simpa [next, endpoints] using residual
    · simpa [next, endpoints, same, idle role same] using related.2 role

theorem run_to_machine {bisimulations : Bisimulations system}
    {trace : List (FifoEvent n Label SortName)} {before after : Configuration n Label SortName}
    {machine : Cfsm.Configuration system} (related : Related bisimulations before machine)
    (run : Run Configuration.step trace before after) :
    ∃ next, Run Cfsm.Step trace machine next ∧ Related bisimulations after next := by
  induction run generalizing machine with
  | empty => exact ⟨machine, .empty, related⟩
  | cons head _ ih =>
    obtain ⟨middle, step, agrees⟩ := step_to_machine related head
    obtain ⟨next, rest, residual⟩ := ih agrees
    exact ⟨next, .cons step rest, residual⟩

theorem run_to_local {bisimulations : Bisimulations system}
    {trace : List (FifoEvent n Label SortName)} {source : Configuration n Label SortName}
    {before after : Cfsm.Configuration system} (related : Related bisimulations source before)
    (run : Run Cfsm.Step trace before after) :
    ∃ next, Run Configuration.step trace source next ∧ Related bisimulations next after := by
  induction run generalizing source with
  | empty => exact ⟨source, .empty, related⟩
  | cons head _ ih =>
    obtain ⟨middle, step, agrees⟩ := step_to_local related head
    obtain ⟨next, rest, residual⟩ := ih agrees
    exact ⟨next, .cons step rest, residual⟩

/-- Endpoint bisimulations lift to the unbounded FIFO product and preserve
every finite trace. The run lemmas also relate the residual endpoints and queues. -/
theorem fifo_traces_iff {bisimulations : Bisimulations system}
    {trace : List (FifoEvent n Label SortName)} {source : Configuration n Label SortName}
    {machine : Cfsm.Configuration system} (related : Related bisimulations source machine) :
    Configuration.traces source trace ↔ ∃ after, Run Cfsm.Step trace machine after := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨next, path, _⟩ := run_to_machine related run
    exact ⟨next, path⟩
  · rintro ⟨_, run⟩
    obtain ⟨next, path, _⟩ := run_to_local related run
    exact ⟨next, path⟩

end Mpst.Scoped.Async
