import Mpst.Theory.Fifo.Liveness

namespace Mpst.Cfsm

variable {n : Nat} {Message State : Type} {step : Event n Message → State → State → Prop}

abbrev ScheduleKey (n : Nat) := Direction × Channel n

def Event.scheduleKey (event : Event n Message) : ScheduleKey n :=
  (event.direction, event.channel)

/-- Two enabled receives on a single channel consume the same message. -/
def ReceiveUnique (step : Event n Message → State → State → Prop) : Prop :=
  ∀ ⦃state left right : State⦄ ⦃channel message other⦄,
    step ⟨.receive, channel, message⟩ state left →
      step ⟨.receive, channel, other⟩ state right → message = other

private theorem serves_of_enabled_key (unique : ReceiveUnique step) {state left right : State}
    {action pending : Event n Message} (first : step action state left) (second : step pending state right)
    (key : action.scheduleKey = pending.scheduleKey) : action.Serves pending := by
  obtain ⟨direction, channel⟩ := Prod.mk.inj key
  refine ⟨direction, channel, ?_⟩
  intro receives
  rcases action with ⟨actionDir, actionChannel, actionMessage⟩
  rcases pending with ⟨pendingDir, pendingChannel, pendingMessage⟩
  cases direction
  cases channel
  cases receives
  exact unique first second

private def Choice (step : Event n Message → State → State → Prop)
    (key : Option (ScheduleKey n)) (state : State) (picked : Option (Event n Message × State)) : Prop :=
  (match picked with
  | none => ∀ event next, ¬ step event state next
  | some (event, next) => step event state next) ∧
  (∀ event next, step event state next → key = some event.scheduleKey →
    ∃ performed after, picked = some (performed, after) ∧ performed.scheduleKey = event.scheduleKey)

private theorem exists_choice (key : Option (ScheduleKey n)) (state : State) :
    ∃ picked, Choice step key state picked := by
  classical
  by_cases suitable : ∃ event next, step event state next ∧ key = some event.scheduleKey
  · obtain ⟨event, next, move, matchesKey⟩ := suitable
    exact ⟨some (event, next), move, fun _ _ _ h => ⟨event, next, rfl, Option.some.inj (matchesKey.symm.trans h)⟩⟩
  by_cases available : ∃ event next, step event state next
  · obtain ⟨event, next, move⟩ := available
    exact ⟨some (event, next), move, fun action after moved h => (suitable ⟨action, after, moved, h⟩).elim⟩
  · refine ⟨none, fun event next move => available ⟨event, next, move⟩, ?_⟩
    exact fun event next move _ => (available ⟨event, next, move⟩).elim

private noncomputable def choose (agenda : Nat → Option (ScheduleKey n)) (i : Nat) (state : State) :
    Option (Event n Message × State) :=
  (exists_choice (step := step) (agenda i) state).choose

private theorem choose_spec (agenda : Nat → Option (ScheduleKey n)) (i : Nat) (state : State) :
    Choice step (agenda i) state (choose (step := step) agenda i state) :=
  (exists_choice (step := step) (agenda i) state).choose_spec

private noncomputable def scheduleStates (agenda : Nat → Option (ScheduleKey n)) (initial : State) :
    Nat → State
  | 0 => initial
  | i + 1 =>
    let current := scheduleStates agenda initial i
    ((choose (step := step) agenda i current).map Prod.snd).getD current

private noncomputable def schedule (agenda : Nat → Option (ScheduleKey n)) (initial : State) :
    Execution step where
  states := scheduleStates (step := step) agenda initial
  events i := (choose (step := step) agenda i (scheduleStates (step := step) agenda initial i)).map Prod.fst
  follows i := by
    have picked := (choose_spec (step := step) agenda i (scheduleStates (step := step) agenda initial i)).1
    cases chosen : choose (step := step) agenda i (scheduleStates (step := step) agenda initial i) with
    | none => simpa [ExecutionStep, scheduleStates, chosen] using picked
    | some pair =>
      obtain ⟨event, next⟩ := pair
      simpa [ExecutionStep, scheduleStates, chosen] using picked

private theorem Execution.enabled_until_served (persistent : Persistent step) (execution : Execution step)
    {i : Nat} {event : Event n Message} {next : State} (enabled : step event (execution.states i) next)
    (unserved : ∀ j, i ≤ j → ∀ action, execution.events j = some action → ¬ action.Serves event) :
    ∀ offset, ∃ after, step event (execution.states (i + offset)) after := by
  intro offset
  induction offset with
  | zero => exact ⟨next, enabled⟩
  | succ offset ih =>
    obtain ⟨after, available⟩ := ih
    have follows := execution.follows (i + offset)
    cases dispatch : execution.events (i + offset) with
    | none =>
      simp only [ExecutionStep, dispatch] at follows
      exact (follows.2 event after available).elim
    | some action =>
      simp only [ExecutionStep, dispatch] at follows
      exact persistent follows available (unserved _ (Nat.le_add_right i offset) action dispatch)

/-- A recurring agenda gives a fair execution whenever enabled requests
persist until served. Queue heads make enabled receive payloads unique. -/
private theorem exists_fair_of_agenda (persistent : Persistent step) (unique : ReceiveUnique step)
    (agenda : Nat → Option (ScheduleKey n))
    (recurs : ∀ i (event : Event n Message), ∃ j, i ≤ j ∧ agenda j = some event.scheduleKey)
    (initial : State) : ∃ execution : Execution step, execution.states 0 = initial ∧ execution.Fair := by
  classical
  refine ⟨schedule agenda initial, rfl, ?_⟩
  intro i pending next available
  let execution := schedule (step := step) agenda initial
  change step pending (execution.states i) next at available
  change ∃ j, i ≤ j ∧ ∃ action, execution.events j = some action ∧ action.Serves pending
  apply Classical.byContradiction
  intro unfair
  have unserved j (later : i ≤ j) action (emitted : execution.events j = some action) :
      ¬ action.Serves pending :=
    fun served => unfair ⟨j, later, action, emitted, served⟩
  obtain ⟨j, later, scheduled⟩ := recurs i pending
  obtain ⟨after, stillEnabled⟩ := execution.enabled_until_served persistent available unserved (j - i)
  rw [Nat.add_sub_of_le later] at stillEnabled
  have choice := choose_spec (step := step) agenda j (execution.states j)
  obtain ⟨action, final, chosen, sameKey⟩ := choice.2 pending after stillEnabled scheduled
  have emitted : execution.events j = some action := by
    change (choose agenda j (execution.states j)).map Prod.fst = some action
    rw [chosen]
    rfl
  have performed : step action (execution.states j) final := by
    have move := choice.1
    rw [chosen] at move
    exact move
  exact unserved j later action emitted (serves_of_enabled_key unique performed stillEnabled sameKey)

private def channels (n : Nat) : List (Channel n) :=
  (List.finRange n).flatMap fun sender =>
    (List.finRange n).filterMap fun receiver =>
      if distinct : sender ≠ receiver then some ⟨sender, receiver, distinct⟩ else none

private theorem mem_channels (channel : Channel n) : channel ∈ channels n := by
  unfold channels
  refine List.mem_flatMap.mpr ⟨channel.sender, List.mem_finRange _, ?_⟩
  refine List.mem_filterMap.mpr ⟨channel.receiver, List.mem_finRange _, ?_⟩
  simp [channel.distinct]

private def agendaKeys (n : Nat) : List (ScheduleKey n) :=
  (channels n).flatMap fun channel => [(.send, channel), (.receive, channel)]

private theorem event_key_present (event : Event n Message) : event.scheduleKey ∈ agendaKeys n := by
  refine List.mem_flatMap.mpr ⟨event.channel, mem_channels _, ?_⟩
  cases direction : event.direction <;> simp [Event.scheduleKey, direction]

private def roundRobin (n i : Nat) : Option (ScheduleKey n) :=
  (agendaKeys n)[i % (agendaKeys n).length]?

/-- A finite set of channels admits a fair round-robin schedule. At each
index the scheduler serves its scheduled channel and direction if enabled,
and otherwise takes any available action. -/
theorem exists_fair (persistent : Persistent step) (unique : ReceiveUnique step)
    (initial : State) : ∃ execution : Execution step, execution.states 0 = initial ∧ execution.Fair := by
  apply exists_fair_of_agenda persistent unique (roundRobin n) ?_ initial
  intro i event
  obtain ⟨k, less, atKey⟩ := List.mem_iff_getElem.mp (event_key_present event)
  let count := (agendaKeys n).length
  have byThen : i ≤ i * count := Nat.le_mul_of_pos_right i (Nat.zero_lt_of_lt less)
  refine ⟨i * count + k, Nat.le_trans byThen (Nat.le_add_right _ _), ?_⟩
  change (agendaKeys n)[(i * count + k) % count]? = some event.scheduleKey
  have cycles : (i * count + k) % count = k := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt less, Nat.zero_add, Nat.mod_eq_of_lt less]
  rw [cycles, List.getElem?_eq_getElem less, atKey]

end Mpst.Cfsm
