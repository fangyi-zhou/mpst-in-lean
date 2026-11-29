import Mpst.Theory.FifoTrace
import Mpst.Theory.FifoProduct
import Mpst.Scoped.AsyncRefinement

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}
local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName

/-- The local action performed by the subject of a FIFO event. -/
def endpointAction (event : Fifo) : Act :=
  ⟨event.direction, peer event, event.message.1, event.message.2⟩

/-- Restrict a FIFO trace to the actions of one participant. -/
def endpointTrace (role : Fin n) (trace : List Fifo) : List Act :=
  trace.filterMap fun event => if event.subject = role then some (endpointAction event) else none

/-- The endpoint trace is a valid local run for that participant. -/
theorem Configuration.endpoint_run {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (role : Fin n) :
    Run (fun (action : Act) =>
      Local.Step action.direction action.peer action.label action.sorts)
      (endpointTrace role trace) (before.endpoints role) (after.endpoints role) := by
  induction run with
  | empty => exact .empty
  | @cons event first middle last remaining move _ ih =>
    by_cases active : event.subject = role
    · subst role
      have original := Run.cons (event := endpointAction event)
        (step := fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts) move.1 ih
      simpa [endpointTrace] using original
    · have idle := move.2.1 role (Ne.symm active)
      simpa [endpointTrace, active, idle] using ih

/-- Read a peer-specific subsequence of an endpoint trace. -/
def endpointMessages (direction : Direction) (other : Fin n) (trace : List Act) :
    List (Label × List SortName) :=
  trace.filterMap fun action =>
    if action.direction = direction ∧ action.peer = other then some (action.label, action.sorts) else none

private theorem selected_channel {event : Fifo} {direction : Direction} {channel : Cfsm.Channel n}
    (sameDirection : event.direction = direction) :
    (event.subject = (if direction = .send then channel.sender else channel.receiver) ∧
      peer event = (if direction = .send then channel.receiver else channel.sender)) ↔
    event.channel = channel := by
  refine ⟨?_, ?_⟩
  · rintro ⟨subject, other⟩
    let representative : Fifo := ⟨direction, channel, event.message⟩
    have sampleSubject : representative.subject =
        (if direction = .send then channel.sender else channel.receiver) := by
      cases direction <;> rfl
    have samplePeer : peer representative =
        (if direction = .send then channel.receiver else channel.sender) := by
      cases direction <;> rfl
    have sameKey := Cfsm.Event.key_of_subject_peer (second := representative) sameDirection
      (subject.trans sampleSubject.symm) (other.trans samplePeer.symm)
    exact congrArg Prod.snd sameKey
  · intro rfl
    cases direction <;> simp [Cfsm.Event.subject, peer, sameDirection]

/-- Filtering a local trace by peer and direction recovers the corresponding
messages of the global trace. -/
theorem endpointMessages_endpointTrace (direction : Direction) (channel : Cfsm.Channel n) (trace : List Fifo) :
    endpointMessages direction (if direction = .send then channel.receiver else channel.sender)
      (endpointTrace (if direction = .send then channel.sender else channel.receiver) trace) =
    Cfsm.channelMessages direction channel trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    by_cases sameDirection : event.direction = direction
    · by_cases onChannel : event.channel = channel
      · obtain ⟨subject, other⟩ := (selected_channel sameDirection).mpr onChannel
        simp [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages,
          sameDirection, onChannel, subject, other] at ih ⊢
        rw [ih]
      · by_cases subject : event.subject = (if direction = .send then channel.sender else channel.receiver)
        · have other : peer event ≠ (if direction = .send then channel.receiver else channel.sender) :=
            fun same => onChannel ((selected_channel sameDirection).mp ⟨subject, same⟩)
          simpa [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages,
            sameDirection, onChannel, subject, other] using ih
        · simpa [endpointTrace, endpointMessages, Cfsm.channelMessages,
            sameDirection, onChannel, subject] using ih
    · by_cases subject : event.subject = (if direction = .send then channel.sender else channel.receiver) <;>
        simpa [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages, sameDirection, subject] using ih

theorem Configuration.queue_balance {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (channel : Cfsm.Channel n) :
    before.queues channel ++ Cfsm.channelMessages .send channel trace =
      Cfsm.channelMessages .receive channel trace ++ after.queues channel :=
  Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) run channel

end Mpst.Scoped.Async
