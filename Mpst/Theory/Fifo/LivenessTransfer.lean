import Mpst.Theory.Fifo.ExecutionPrefix
import Mpst.Theory.Fifo.Product
import Mpst.Theory.Fifo.Trace

namespace Mpst.Cfsm.Execution

variable {n : Nat} {Message State Reference : Type}
variable {step : Event n Message → State → State → Prop}
variable {refStep : Event n Message → Reference → Reference → Prop}

def channelCount (run : Execution step) (direction : Direction) (channel : Channel n) (time : Nat) : Nat :=
  (channelMessages direction channel (run.traceBefore time)).length

theorem channelCount_mono (run : Execution step) (direction : Direction) (channel : Channel n)
    {first last : Nat} (order : first ≤ last) :
    run.channelCount direction channel first ≤ run.channelCount direction channel last :=
  ((run.traceBefore_prefix order).filterMap _).length_le

private theorem queue_length_balance (run : Execution step) (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (channel : Channel n) (time : Nat) :
    (queues (run.states 0) channel).length + run.channelCount .send channel time =
      run.channelCount .receive channel time + (queues (run.states time) channel).length := by
  have lengths := congrArg List.length
    (queue_balance queues tracks (run.traceBefore_runs time) channel)
  simpa only [channelCount, List.length_append] using lengths

private theorem receive_count_succ {run : Execution step} {channel : Channel n} {message : Message} {time : Nat}
    (received : run.events time = some ⟨.receive, channel, message⟩) :
    run.channelCount .receive channel (time + 1) = run.channelCount .receive channel time + 1 := by
  simp [channelCount, traceBefore_succ, received, channelMessages]

private theorem exists_receive_of_increased_count {run : Execution step} {channel : Channel n} {first last : Nat}
    (growth : run.channelCount .receive channel first < run.channelCount .receive channel last) :
    ∃ time, first ≤ time ∧ ∃ message, run.events time = some ⟨.receive, channel, message⟩ := by
  have moves : first ≤ last := by
    by_cases bound : first ≤ last
    · exact bound
    · exact (Nat.not_lt_of_ge (run.channelCount_mono .receive channel (by omega)) growth).elim
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le moves
  let arrivals := channelMessages .receive channel ((run.suffix first).traceBefore gap)
  have someReceive : arrivals ≠ [] := by
    intro none
    simp only [channelCount, traceBefore_add, channelMessages, List.filterMap_append, List.length_append] at growth
    change _ < _ + arrivals.length at growth
    rw [none] at growth
    simp only [List.length_nil, Nat.add_zero, Nat.lt_irrefl] at growth
  cases seen : arrivals with
  | nil => exact (someReceive seen).elim
  | cons head tail =>
    have present : head ∈ arrivals := seen.symm ▸ List.mem_cons_self
    obtain ⟨event, member, kept⟩ := List.mem_filterMap.mp present
    obtain ⟨index, _, fired⟩ := mem_traceBefore_iff.mp member
    have paired : event.direction = .receive ∧ event.channel = channel := by
      split at kept
      · assumption
      · cases kept
    obtain ⟨direction, channel', message⟩ := event
    obtain ⟨rfl, rfl⟩ := paired
    exact ⟨first + index, Nat.le_add_right _ _, message, fired⟩

private theorem trace_without_receive {run : Execution step} (channel : Channel n) (start cut : Nat)
    (absent : ¬ ∃ time, start ≤ time ∧ ∃ message, run.events time = some ⟨.receive, channel, message⟩) :
    ∀ event ∈ (run.suffix start).traceBefore cut, ¬ (event.direction = .receive ∧ event.channel = channel) := by
  intro event member same
  obtain ⟨index, _, fired⟩ := mem_traceBefore_iff.mp member
  obtain ⟨direction, actual, message⟩ := event
  obtain ⟨rfl, rfl⟩ := same
  exact absent ⟨start + index, Nat.le_add_right _ _, message, fired⟩

private theorem waiting_without_receive {waiting : State → Channel n → Prop}
    (keeps : ∀ {event before after} {channel : Channel n}, step event before after → waiting before channel →
      (event.direction = .receive ∧ event.channel = channel) ∨ waiting after channel)
    {before after : State} {trace : List (Event n Message)} {channel : Channel n}
    (run : Run step trace before after) (absent : ∀ event ∈ trace, ¬ (event.direction = .receive ∧ event.channel = channel))
    (waitingNow : waiting before channel) : waiting after channel := by
  induction run with
  | empty => exact waitingNow
  | cons move _ ih =>
    have still := (keeps move waitingNow).resolve_left (absent _ List.mem_cons_self)
    exact ih (fun event member => absent event (List.mem_cons_of_mem _ member)) still

/-- If the suffix of an execution is live, its finite prefix is live
as well. A queued head or exposed wait either sees a receive during the
prefix or persists into the live suffix. -/
theorem Live.of_suffix {run : Execution step} {queues : State → Queues n Message}
    {waiting : State → Channel n → Prop} {cut : Nat}
    (live : (run.suffix cut).Live queues waiting)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (keeps : ∀ {event before after} {channel : Channel n}, step event before after → waiting before channel →
      (event.direction = .receive ∧ event.channel = channel) ∨ waiting after channel) :
    run.Live queues waiting := by
  have eventuallyReceives (start : Nat) (channel : Channel n)
      (obligation : waiting (run.states start) channel ∨
        ∃ message tail, queues (run.states start) channel = message :: tail) :
      ∃ time, start ≤ time ∧ ∃ message, run.events time = some ⟨.receive, channel, message⟩ := by
    apply Classical.byContradiction
    intro absent
    have trace : Run step ((run.suffix start).traceBefore cut) (run.states start) (run.states (start + cut)) :=
      (run.suffix start).traceBefore_runs cut
    have absentTrace := trace_without_receive channel start cut absent
    rcases obligation with waits | ⟨message, tail, queued⟩
    · have still := waiting_without_receive (step := step) keeps trace absentTrace waits
      have atSuffix : waiting ((run.suffix cut).states start) channel := by
        change waiting (run.states (cut + start)) channel
        rwa [Nat.add_comm cut start]
      obtain ⟨time, later, message, fired⟩ := live.2 start channel atSuffix
      exact absent ⟨cut + time, by omega, message, fired⟩
    · have receivedNone : channelMessages .receive channel ((run.suffix start).traceBefore cut) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro message appears
        obtain ⟨event, member, picked⟩ := List.mem_filterMap.mp appears
        simp [show ¬ (event.direction = .receive ∧ event.channel = channel) from
          absentTrace event member] at picked
      have balance := queue_balance queues tracks trace channel
      rw [receivedNone, List.nil_append] at balance
      have atSuffix : queues ((run.suffix cut).states start) channel =
          message :: (tail ++ channelMessages .send channel ((run.suffix start).traceBefore cut)) := by
        change queues (run.states (cut + start)) channel = _
        rw [Nat.add_comm cut start, ← balance, queued]
        rfl
      obtain ⟨time, later, fired⟩ := live.1 start channel _ _ atSuffix
      exact absent ⟨cut + time, by omega, message, fired⟩
  constructor
  · intro start channel message tail queued
    obtain ⟨time, later, _, received⟩ := eventuallyReceives start channel (.inr ⟨message, tail, queued⟩)
    obtain ⟨first, started, _, fired⟩ := run.first_receive_head queues tracks queued later received
    exact ⟨first, started, fired⟩
  · intro start channel waits
    exact eventuallyReceives start channel (.inl waits)

/-- Every head currently in a queue is eventually consumed. -/
def Drains (run : Execution step) (queues : State → Queues n Message) : Prop :=
  ∀ i channel message rest, queues (run.states i) channel = message :: rest →
    ∃ j, i ≤ j ∧ run.events j = some ⟨.receive, channel, message⟩

theorem Drains.suffix {run : Execution step} {queues : State → Queues n Message}
    (drains : run.Drains queues) (start : Nat) : (run.suffix start).Drains queues :=
  (Live.suffix (waiting := fun _ _ => False) ⟨drains, fun _ _ no => no.elim⟩ start).1

/-- Draining the queues on the suffix also delivers any queued heads
present in the finite prefix. -/
theorem Drains.of_suffix {run : Execution step} {queues : State → Queues n Message} {cut : Nat}
    (drains : (run.suffix cut).Drains queues)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after)) :
    run.Drains queues :=
  (Live.of_suffix (waiting := fun _ _ => False) ⟨drains, fun _ _ no => no.elim⟩ tracks
    (fun _ no => no.elim)).1

/-- If every queue head is eventually consumed, any finite number of
messages already sent (or initially queued) is eventually received. -/
theorem Drains.eventually_receives_count {run : Execution step} {queues : State → Queues n Message}
    (drains : run.Drains queues)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (channel : Channel n) (bound start : Nat)
    (sent : bound ≤ (queues (run.states 0) channel).length + run.channelCount .send channel start) :
    ∃ time, start ≤ time ∧ bound ≤ run.channelCount .receive channel time := by
  induction bound generalizing start with
  | zero => exact ⟨start, Nat.le_refl _, Nat.zero_le _⟩
  | succ bound ih =>
    obtain ⟨middle, later, received⟩ := ih start (Nat.le_trans (Nat.le_succ _) sent)
    by_cases already : bound + 1 ≤ run.channelCount .receive channel middle
    · exact ⟨middle, later, already⟩
    · have balance := queue_length_balance run queues tracks channel middle
      have counts := run.channelCount_mono .send channel later
      cases pending : queues (run.states middle) channel with
      | nil =>
        rw [pending, List.length_nil, Nat.add_zero] at balance
        omega
      | cons message tail =>
        obtain ⟨index, waited, fires⟩ := drains middle channel message tail pending
        have before := run.channelCount_mono .receive channel waited
        have after := receive_count_succ fires
        exact ⟨index + 1, Nat.le_trans later (Nat.le_trans waited (Nat.le_succ _)), by omega⟩

/-- A draining execution receives every initially queued message in
FIFO order, before receiving any later send on the same channel. -/
theorem Drains.initial_queue_prefix {run : Execution step} {queues : State → Queues n Message}
    (drains : run.Drains queues)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (channel : Channel n) :
    ∃ time, queues (run.states 0) channel <+: channelMessages .receive channel (run.traceBefore time) := by
  let initial := queues (run.states 0) channel
  obtain ⟨time, _, enough⟩ := drains.eventually_receives_count tracks channel initial.length 0 (Nat.le_add_right _ _)
  let sent := channelMessages .send channel (run.traceBefore time)
  let delivered := channelMessages .receive channel (run.traceBefore time)
  have mass : initial ++ sent = delivered ++ queues (run.states time) channel :=
    queue_balance queues tracks (run.traceBefore_runs time) channel
  have deliveredPrefix : delivered <+: initial ++ sent := mass.symm ▸ List.prefix_append _ _
  have originalPrefix : initial <+: initial ++ sent := List.prefix_append _ _
  refine ⟨time, ?_⟩
  rw [List.prefix_iff_eq_take] at deliveredPrefix originalPrefix ⊢
  have within : initial.length ≤ delivered.length := enough
  change initial = (delivered.take initial.length)
  rw [deliveredPrefix, List.take_take, Nat.min_eq_left within]
  exact originalPrefix

/-- A draining continuation receives all messages already sent in a finite
run, in FIFO order after any messages that were initially queued. -/
theorem Drains.sent_prefix_of_run {run : Execution step} {queues : State → Queues n Message}
    (drains : run.Drains queues)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    {source cut : State} {trace : List (Event n Message)} (earlier : Run step trace source cut)
    (begins : run.states 0 = cut) (channel : Channel n) :
    ∃ time, (queues source channel ++ channelMessages .send channel trace) <+:
      channelMessages .receive channel (trace ++ run.traceBefore time) := by
  obtain ⟨time, remainder, drained⟩ := drains.initial_queue_prefix tracks channel
  rw [begins] at drained
  refine ⟨time, remainder, ?_⟩
  rw [queue_balance queues tracks earlier channel, List.append_assoc, drained]
  exact List.filterMap_append.symm

/-- A continuously awaited channel receives arbitrarily many messages
in a live execution. -/
theorem Live.unbounded_receives_of_continuous_wait {run : Execution step}
    {queues : State → Queues n Message} {waiting : State → Channel n → Prop}
    (live : run.Live queues waiting) (channel : Channel n) (start : Nat)
    (waits : ∀ time, start ≤ time → waiting (run.states time) channel) (count : Nat) :
    ∃ time, start ≤ time ∧ count ≤ run.channelCount .receive channel time := by
  induction count with
  | zero => exact ⟨start, Nat.le_refl _, Nat.zero_le _⟩
  | succ count ih =>
    obtain ⟨before, later, bound⟩ := ih
    obtain ⟨index, reached, message, fires⟩ := live.2 before channel (waits before later)
    have enough := Nat.le_trans bound (run.channelCount_mono .receive channel reached)
    refine ⟨index + 1, Nat.le_trans (Nat.le_trans later reached) (Nat.le_succ _), ?_⟩
    rw [receive_count_succ fires]
    exact Nat.succ_le_succ enough

/-- Queued-message progress transfers if the reference sends at least as
many messages on each channel as the new execution, and the new execution
eventually performs at least as many receives as the reference. The
comparison uses finite count bounds at possibly different times. -/
theorem Drains.of_cofinal_counts {run : Execution step} {reference : Execution refStep}
    {queues : State → Queues n Message} {refQueues : Reference → Queues n Message}
    (drains : reference.Drains refQueues)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (refTracks : ∀ {event before after}, refStep event before after →
      QueueStep event (refQueues before) (refQueues after))
    (initial : ∀ channel, (queues (run.states 0) channel).length ≤ (refQueues (reference.states 0) channel).length)
    (sends : ∀ channel time, ∃ later, run.channelCount .send channel time ≤ reference.channelCount .send channel later)
    (receives : ∀ channel time, ∃ later, reference.channelCount .receive channel time ≤ run.channelCount .receive channel later) :
    run.Drains queues := by
  intro time channel message rest waiting
  have inFlight := queue_length_balance run queues tracks channel time
  rw [waiting, List.length_cons] at inFlight
  obtain ⟨testTime, enoughSends⟩ := sends channel time
  have bound : run.channelCount .receive channel time + 1 ≤
      (refQueues (reference.states 0) channel).length + reference.channelCount .send channel testTime := by
    have initialCounts := initial channel
    omega
  obtain ⟨consumed, _, all⟩ :=
    drains.eventually_receives_count refTracks channel (run.channelCount .receive channel time + 1) testTime bound
  obtain ⟨catchUp, atLeast⟩ := receives channel consumed
  have increased : run.channelCount .receive channel time < run.channelCount .receive channel catchUp := by omega
  obtain ⟨index, later, _, receivesSome⟩ := exists_receive_of_increased_count increased
  obtain ⟨first, begins, _, exactHead⟩ := run.first_receive_head queues tracks waiting later receivesSome
  exact ⟨first, begins, exactHead⟩

end Mpst.Cfsm.Execution
