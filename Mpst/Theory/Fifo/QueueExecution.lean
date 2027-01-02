import Mpst.Theory.Fifo.QueueReplay
import Mpst.Theory.Fifo.LivenessTransfer

namespace Mpst.Cfsm

variable {n : Nat} {Message : Type}

abbrev QueueExecution (n : Nat) (Message : Type) :=
  Execution (QueueStep (n := n) (Message := Message))

local notation "Fifo" => Event n Message
local notation "Exec" => QueueExecution n Message

/-- Forget controls in an execution with an event at every time. Its
queue transitions and exact event sequence are preserved. -/
def Execution.toQueueExecution {State : Type} {step : Fifo → State → State → Prop}
    (run : Execution step) (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    (total : ∀ time, ∃ event, run.events time = some event) : Exec where
  states time := queues (run.states time)
  events := run.events
  follows time := by
    obtain ⟨event, fired⟩ := total time
    rw [fired]
    exact tracks (Execution.event_step fired)

/-- The sends and receives on a drained channel starting empty have
exactly the same finite message prefixes, including all payloads. -/
theorem QueueExecution.channel_prefixes_equivalent {run : Exec} {channel : Channel n}
    (empty : run.states 0 channel = []) (drains : run.Drains id) (messages : List Message) :
    (∃ cut, messages <+: channelMessages .send channel (run.traceBefore cut)) ↔
    (∃ cut, messages <+: channelMessages .receive channel (run.traceBefore cut)) := by
  have balance time : channelMessages .send channel (run.traceBefore time) =
      channelMessages .receive channel (run.traceBefore time) ++ run.states time channel := by
    simpa only [id_eq, empty, List.nil_append] using
      queue_balance id (fun step => step) (run.traceBefore_runs time) channel
  have inSends time : channelMessages .receive channel (run.traceBefore time) <+:
      channelMessages .send channel (run.traceBefore time) := ⟨_, (balance time).symm⟩
  constructor
  · rintro ⟨cut, included⟩
    obtain ⟨later, order, enough⟩ := drains.eventually_receives_count (fun step => step) channel
      (run.channelCount .send channel cut) cut (by simp [empty])
    have earlier := (run.traceBefore_prefix order).filterMap
      (fun event => if event.direction = .send ∧ event.channel = channel then some event.message else none)
    exact ⟨later, included.trans (List.prefix_of_prefix_length_le earlier (inSends later) enough)⟩
  · rintro ⟨cut, included⟩
    exact ⟨cut, included.trans (inSends cut)⟩

private theorem QueueExecution.receive_on_used_channel {run : Exec} {channel : Channel n}
    (drains : run.Drains id) (used : ∃ time event, run.events time = some event ∧ event.channel = channel) :
    ∃ time message, run.events time = some ⟨.receive, channel, message⟩ := by
  obtain ⟨time, ⟨direction, key, message⟩, fires, same⟩ := used
  change key = channel at same
  subst key
  cases direction with
  | receive => exact ⟨time, message, fires⟩
  | send =>
    have appended : run.states (time + 1) channel = run.states time channel ++ [message] :=
      (Execution.event_step fires).1
    have pending : run.states (time + 1) channel ≠ [] := by simp [appended]
    obtain ⟨head, rest, queue⟩ := List.exists_cons_of_ne_nil pending
    obtain ⟨later, _, received⟩ := drains (time + 1) channel head rest queue
    exact ⟨later, head, received⟩

/-- Remove the first complete pair from a used channel of an execution
that eventually delivers every queued head. The remaining execution
has the original suffix and still eventually delivers every queued head. -/
theorem QueueExecution.cancel_first_pair {run : Exec} {channel : Channel n}
    (empty : run.states 0 = emptyQueues) (drains : run.Drains id)
    (used : ∃ time event, run.events time = some event ∧ event.channel = channel) :
    ∃ (cut : Nat) (front middle rest : List Fifo) (message : Message) (reduced : Exec),
      run.traceBefore cut = front ++ ⟨.send, channel, message⟩ :: (middle ++ ⟨.receive, channel, message⟩ :: rest) ∧
      (∀ event ∈ front, event.channel ≠ channel) ∧
      (∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel) ∧
      reduced.states 0 = emptyQueues ∧ reduced.Drains id ∧
      reduced.traceBefore (front ++ middle ++ rest).length = front ++ middle ++ rest ∧
      reduced.suffix (front ++ middle ++ rest).length = run.suffix cut := by
  obtain ⟨time, received, fires⟩ := QueueExecution.receive_on_used_channel drains used
  have member : (⟨.receive, channel, received⟩ : Fifo) ∈ run.traceBefore (time + 1) :=
    Execution.mem_traceBefore_iff.mpr ⟨time, Nat.lt_succ_self _, fires⟩
  have prefixRun := run.traceBefore_runs (time + 1)
  rw [empty] at prefixRun
  obtain ⟨front, middle, rest, message, shape, untouched, noReceive⟩ :=
    QueueStep.first_message_pair_of_receive prefixRun rfl member
  have keeps := QueueStep.cancel_first_message (shape ▸ prefixRun) rfl untouched noReceive
  let continues := run.suffix (time + 1)
  have preserves {tail : Exec} {event before} (move : QueueStep event before (tail.states 0))
      (tailDrains : tail.Drains id) : (tail.prepend move).Drains id := by
    have same : (tail.prepend move).suffix 1 = tail := by
      cases tail
      simp [Execution.prepend, Execution.suffix, Nat.one_add]
    exact Execution.Drains.of_suffix (same.symm ▸ tailDrains) (fun queued => queued)
  obtain ⟨reduced, begins, stillDrains, trace, _, tail⟩ := Execution.exists_prepend_run_with
    (keeps := fun run : Exec => run.Drains id) preserves keeps continues rfl (drains.suffix (time + 1))
  exact ⟨time + 1, front, middle, rest, message, reduced, shape, untouched, noReceive, begins, stillDrains, trace, tail⟩

end Mpst.Cfsm
