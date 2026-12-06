import Mpst.Scoped.CharacteristicPrefixReplay
import Mpst.Scoped.AsyncExecutionLiveness

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

/-- A receive from the reference execution is already enabled once its
receiver has the same local history and its sender has reached at least
the sending prefix of the reference. Additional sends only append to the
queue. -/
theorem enabled_receive_of_causal_prefix {run reference : Exec}
    {channel : Cfsm.Channel n} {message : Label × List SortName} {time tested : Nat}
    (initial : run.states 0 = reference.states 0)
    (unique : Local.Unambiguous ((run.states 0).endpoints channel.receiver))
    (receives : endpointTrace channel.receiver (run.traceBefore time) =
      endpointTrace channel.receiver (reference.traceBefore tested))
    (sends : endpointTrace channel.sender (reference.traceBefore tested) <+:
      endpointTrace channel.sender (run.traceBefore time))
    (fired : reference.events tested = some ⟨.receive, channel, message⟩) :
    ∃ after, Configuration.step ⟨.receive, channel, message⟩ (run.states time) after := by
  have original := Cfsm.Execution.event_step fired
  have sameEndpoint := endpoint_eq_of_same_trace
    (congrArg (fun state => state.endpoints channel.receiver) initial) unique receives
  have sameReceives : Cfsm.channelMessages .receive channel (run.traceBefore time) =
      Cfsm.channelMessages .receive channel (reference.traceBefore tested) := by
    rw [← endpointMessages_endpointTrace .receive, ← endpointMessages_endpointTrace .receive]
    exact congrArg (endpointMessages .receive channel.sender) receives
  obtain ⟨more, furtherSends⟩ : Cfsm.channelMessages .send channel (reference.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (run.traceBefore time) := by
    rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
    exact sends.filterMap _
  have originalHead : (reference.states tested).queues channel =
      message :: (reference.states (tested + 1)).queues channel := original.2.2.1
  have atRun := Configuration.queue_balance (run.traceBefore_runs time) channel
  have atReference := Configuration.queue_balance (reference.traceBefore_runs tested) channel
  rw [initial, sameReceives, ← furtherSends, ← List.append_assoc, atReference, List.append_assoc,
    originalHead] at atRun
  have head := List.append_cancel_left atRun
  apply Configuration.enabled_of_endpoint_step (next := (reference.states (tested + 1)).endpoints channel.receiver)
  · exact sameEndpoint.symm ▸ original.1
  · intro _
    exact ⟨_, head.symm⟩

end Mpst.Scoped.Async
