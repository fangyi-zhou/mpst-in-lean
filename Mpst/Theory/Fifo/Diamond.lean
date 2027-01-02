import Mpst.Theory.Fifo.Product

namespace Mpst.Cfsm

variable {n : Nat} {Message : Type}

private theorem QueueStep.diamond_distinct_channels
    {first second : Event n Message} {source left right : Queues n Message}
    (sent : QueueStep first source left) (received : QueueStep second source right)
    (separate : first.channel ≠ second.channel) :
    ∃ final, QueueStep second left final ∧ QueueStep first right final := by
  let final channel := if channel = first.channel then left channel else right channel
  have onFirst : final first.channel = left first.channel := by simp [final]
  have onSecond : final second.channel = right second.channel := by simp [final, Ne.symm separate]
  refine ⟨final, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have unchanged := sent.2 second.channel (Ne.symm separate)
    cases side : second.direction <;> simpa [side, onSecond, unchanged] using received.1
  · intro channel different
    by_cases onLeft : channel = first.channel
    · simp [final, onLeft]
    · rw [show final channel = right channel by simp [final, onLeft], received.2 channel different,
        sent.2 channel onLeft]
  · have unchanged := received.2 first.channel separate
    cases side : first.direction <;> simpa [side, onFirst, unchanged] using sent.1
  · intro channel different
    simp [final, different]

private theorem QueueStep.diamond_send_receive {channel : Channel n} {out input : Message}
    {source sent received : Queues n Message}
    (write : QueueStep ⟨.send, channel, out⟩ source sent)
    (read : QueueStep ⟨.receive, channel, input⟩ source received) :
    ∃ final, QueueStep ⟨.receive, channel, input⟩ sent final ∧
      QueueStep ⟨.send, channel, out⟩ received final := by
  let final other := if other = channel then received other ++ [out] else source other
  have atChannel : final channel = received channel ++ [out] := by simp [final]
  have written : sent channel = source channel ++ [out] := write.1
  have readHead : source channel = input :: received channel := read.1
  refine ⟨final, ⟨?_, ?_⟩, ⟨atChannel, ?_⟩⟩
  · change sent channel = input :: final channel
    rw [written, readHead, List.cons_append, atChannel]
  · intro other different
    simp [final, different, write.2 other different]
  · intro other different
    simp [final, different, read.2 other different]

/-- Enabled actions of different endpoints commute on the queues, including
a send and a receive on the same channel when the receive was already enabled. -/
theorem QueueStep.diamond {first second : Event n Message} {source left right : Queues n Message}
    (leftStep : QueueStep first source left) (rightStep : QueueStep second source right)
    (independent : first.subject ≠ second.subject) :
    ∃ final, QueueStep second left final ∧ QueueStep first right final := by
  by_cases separated : first.channel ≠ second.channel
  · exact leftStep.diamond_distinct_channels rightStep separated
  have shared : first.channel = second.channel := Classical.byContradiction separated
  obtain ⟨dir, channel, msg⟩ := first
  obtain ⟨dir', channel', msg'⟩ := second
  change channel = channel' at shared
  subst channel'
  cases dir <;> cases dir'
  · exact (independent rfl).elim
  · exact leftStep.diamond_send_receive rightStep
  · obtain ⟨final, secondStep, firstStep⟩ := rightStep.diamond_send_receive leftStep
    exact ⟨final, firstStep, secondStep⟩
  · exact (independent rfl).elim

end Mpst.Cfsm
