import Mpst.Theory.Cfsm.Async

namespace Mpst.Cfsm

variable {n : Nat} {Message State : Type}

/-- The messages carried by one direction of a channel in a finite trace. -/
def channelMessages (direction : Direction) (channel : Channel n) (trace : List (Event n Message)) :
    List Message :=
  trace.filterMap fun event =>
    if event.direction = direction ∧ event.channel = channel then some event.message else none

/-- Queue balance for a finite run. The initial queue followed by all sends
is the sequence of receives followed by the residual queue. -/
theorem queue_balance {step : Event n Message → State → State → Prop} (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    {before after : State} {trace : List (Event n Message)}
    (run : Run step trace before after) (channel : Channel n) :
    queues before channel ++ channelMessages .send channel trace =
      channelMessages .receive channel trace ++ queues after channel := by
  induction run with
  | empty => simp [channelMessages]
  | @cons event source middle finish rest moved _ ih =>
    have queue := tracks moved
    by_cases onChannel : event.channel = channel
    · cases direction : event.direction with
      | send =>
        have advanced : queues middle event.channel = queues source event.channel ++ [event.message] := by
          simpa only [direction] using queue.1
        rw [onChannel] at advanced
        simp [channelMessages, direction, onChannel] at ih ⊢
        rw [advanced, List.append_assoc] at ih
        simpa using ih
      | receive =>
        have advanced : queues source event.channel = event.message :: queues middle event.channel := by
          simpa only [direction] using queue.1
        rw [onChannel] at advanced
        simp [channelMessages, direction, onChannel] at ih ⊢
        rw [advanced, List.cons_append, ih]
    · have idle := queue.2 channel (Ne.symm onChannel)
      simpa [channelMessages, onChannel, idle] using ih

end Mpst.Cfsm
