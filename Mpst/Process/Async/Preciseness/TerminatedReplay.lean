import Mpst.Process.Async.TypeError

namespace Mpst.Process.Async

open Scoped (Local)
open Scoped.Async (endpointAction endpointTrace)

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName
local notation "Act" => Scoped.Local.Async.Action (Fin n) Label SortName
local notation "Buffers" => Cfsm.Queues n (Label × List SortName)

private abbrev ActStep (action : Act) : L → L → Prop :=
  Local.Step action.direction action.peer action.label action.sorts

private def CompatibleQueues (hole : Fin n) (actual hypothetical : Buffers) : Prop :=
  (∀ channel, channel.sender = hole → actual channel <+: hypothetical channel) ∧
  (∀ channel, channel.sender ≠ hole → channel.receiver ≠ hole → actual channel = hypothetical channel)

private theorem CompatibleQueues.skip {hole : Fin n} {actual before after : Buffers} {event : Fifo}
    (related : CompatibleQueues hole actual before) (active : event.subject = hole)
    (moves : Cfsm.QueueStep event before after) : CompatibleQueues hole actual after := by
  constructor
  · intro channel sends
    by_cases current : channel = event.channel
    · subst channel
      cases direction : event.direction with
      | send =>
        have extendsQueue : after event.channel = before event.channel ++ [event.message] := by
          simpa only [direction] using moves.1
        rw [extendsQueue]
        exact (related.1 event.channel sends).trans (List.prefix_append _ _)
      | receive =>
        have receives : event.channel.receiver = hole := by simpa [Cfsm.Event.subject, direction] using active
        exact (event.channel.distinct (sends.trans receives.symm)).elim
    · rw [moves.2 channel current]
      exact related.1 channel sends
  · intro channel sender receiver
    have other : channel ≠ event.channel := by
      rintro rfl
      cases direction : event.direction with
      | send => exact sender (by simpa [Cfsm.Event.subject, direction] using active)
      | receive => exact receiver (by simpa [Cfsm.Event.subject, direction] using active)
    rw [moves.2 channel other]
    exact related.2 channel sender receiver

private theorem CompatibleQueues.peer_step {hole : Fin n} {actual next before after : Buffers} {event : Fifo}
    (related : CompatibleQueues hole actual before) (outside : event.subject ≠ hole)
    (reference : Cfsm.QueueStep event before after) (moved : Cfsm.QueueStep event actual next) :
    CompatibleQueues hole next after := by
  constructor
  · intro channel sender
    by_cases same : channel = event.channel
    · subst channel
      cases direction : event.direction with
      | send => exact (outside (by simpa [Cfsm.Event.subject, direction] using sender)).elim
      | receive =>
        have actualCut : actual event.channel = event.message :: next event.channel := by simpa only [direction] using moved.1
        have referenceCut : before event.channel = event.message :: after event.channel := by simpa only [direction] using reference.1
        have prefixQueues := related.1 event.channel sender
        rw [actualCut, referenceCut] at prefixQueues
        obtain ⟨rest, tail⟩ := prefixQueues
        exact ⟨rest, List.cons.inj tail |>.2⟩
    · rw [moved.2 channel same, reference.2 channel same]
      exact related.1 channel sender
  · intro channel sender receiver
    by_cases same : channel = event.channel
    · subst channel
      have equal := related.2 event.channel sender receiver
      cases direction : event.direction with
      | send =>
        have actualSends : next event.channel = actual event.channel ++ [event.message] := by simpa only [direction] using moved.1
        have referenceSends : after event.channel = before event.channel ++ [event.message] := by simpa only [direction] using reference.1
        rw [actualSends, referenceSends, equal]
      | receive =>
        have actualCut : actual event.channel = event.message :: next event.channel := by simpa only [direction] using moved.1
        have referenceCut : before event.channel = event.message :: after event.channel := by simpa only [direction] using reference.1
        rw [actualCut, referenceCut] at equal
        exact List.cons.inj equal |>.2
    · rw [moved.2 channel same, reference.2 channel same]
      exact related.2 channel sender receiver

private theorem replay_peers_or_starvation {hole : Fin n} {before : Types} {ends : Ends} {trace : List Fifo}
    {initial final : Buffers} (queues : Run Cfsm.QueueStep trace initial final)
    (done : Local.Exposes (before.endpoints hole) .end)
    (compatible : CompatibleQueues hole before.queues initial)
    (peers : ∀ role, role ≠ hole →
      Run ActStep (endpointTrace role trace) (before.endpoints role) (ends role)) :
    (∃ performed after, Run Scoped.Async.Configuration.step performed before after ∧ TypeError after) ∨
      ∃ after, Run Scoped.Async.Configuration.step
        (trace.filter fun event => event.subject ≠ hole) before after ∧
        Local.Exposes (after.endpoints hole) .end := by
  induction queues generalizing before with
  | empty => exact .inr ⟨before, .empty, done⟩
  | @cons event referenceBefore referenceAfter rest finish reference _ ih =>
    by_cases active : event.subject = hole
    · have tailPeers (role : Fin n) (outside : role ≠ hole) :
          Run ActStep (endpointTrace role rest) (before.endpoints role) (ends role) := by
        have idle : event.subject ≠ role := active.symm ▸ Ne.symm outside
        simpa [endpointTrace, idle] using peers role outside
      rcases ih done (compatible.skip active reference) tailPeers with fails | ⟨after, run, ends⟩
      · exact .inl fails
      · exact .inr ⟨after, by simpa [active] using run, ends⟩
    · have steps := peers event.subject active
      simp only [endpointTrace, List.filterMap_cons, ite_true, eq_self] at steps
      cases steps with
      | @cons _ _ afterLocal _ _ localMove remaining =>
        by_cases blocked : event.direction = .receive ∧ event.channel.sender = hole ∧
            before.queues event.channel = []
        · have receiver : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, blocked.1]
          have read : TypeWaitsFor before event.channel := by
            refine ⟨event.message.1, event.message.2, afterLocal, ?_⟩
            have move : Local.Step event.direction (Scoped.Async.peer event) event.message.1 event.message.2
                (before.endpoints event.subject) afterLocal := localMove
            simpa [blocked.1, receiver, Scoped.Async.peer] using move
          have cannot := TypeMayAct.not_of_exposes_end
            (blocked.2.1.symm ▸ done : Local.Exposes (before.endpoints event.channel.sender) .end)
            .send event.channel.receiver
          exact .inl ⟨[], before, .empty, .starvation event.channel read blocked.2.2 cannot⟩
        · have ready (receives : event.direction = .receive) :
              ∃ tail, before.queues event.channel = event.message :: tail := by
            have expected : referenceBefore event.channel = event.message :: referenceAfter event.channel :=
              by simpa only [receives] using reference.1
            have receiver : event.channel.receiver ≠ hole := by
              simpa [Cfsm.Event.subject, receives] using active
            by_cases sender : event.channel.sender = hole
            · have prefixQueues := compatible.1 event.channel sender
              cases available : before.queues event.channel with
              | nil => exact (blocked ⟨receives, sender, available⟩).elim
              | cons head tail =>
                rw [available, expected] at prefixQueues
                obtain ⟨rest, same⟩ := prefixQueues
                obtain rfl := (List.cons.inj same).1
                exact ⟨tail, rfl⟩
            · exact ⟨_, (compatible.2 event.channel sender receiver).trans expected⟩
          obtain ⟨buffers, queueMove⟩ := Cfsm.QueueStep.exists_of_enabled event before.queues ready
          let next : Types := ⟨fun role => if role = event.subject then afterLocal else before.endpoints role, buffers⟩
          have moved : Scoped.Async.Configuration.step event before next := by
            refine ⟨?_, ?_, queueMove⟩
            · simpa [next, ActStep, endpointAction, Scoped.Async.EndpointStep] using localMove
            · intro role outside
              simp [next, outside]
          have nextPeers (role : Fin n) (outside : role ≠ hole) :
              Run ActStep (endpointTrace role rest) (next.endpoints role) (ends role) := by
            by_cases owner : role = event.subject
            · subst role
              simpa [next, endpointTrace] using remaining
            · have other := moved.2.1 role owner
              rw [other]
              simpa [endpointTrace, Ne.symm owner] using peers role outside
          have stillDone : Local.Exposes (next.endpoints hole) .end := by
            rw [moved.2.1 hole (Ne.symm active)]
            exact done
          rcases ih stillDone (compatible.peer_step active reference moved.2.2) nextPeers with
            ⟨later, after, run, error⟩ | ⟨after, run, ended⟩
          · exact .inl ⟨event :: later, after, .cons moved run, error⟩
          · exact .inr ⟨after, by simpa [active] using (Run.cons moved run), ended⟩

private theorem messages_without_hole (trace : List Fifo) (hole : Fin n)
    (direction : Direction) (channel : Cfsm.Channel n) :
    Cfsm.channelMessages direction channel (trace.filter fun event => event.subject ≠ hole) =
      if (if direction = .send then channel.sender else channel.receiver) = hole then []
      else Cfsm.channelMessages direction channel trace := by
  rw [← Scoped.Async.endpointMessages_endpointTrace direction,
    ← Scoped.Async.endpointMessages_endpointTrace direction]
  let role := if direction = .send then channel.sender else channel.receiver
  have projected := Scoped.Async.endpointTrace_filter_of_constant trace role
    (fun event => decide (event.subject ≠ hole)) (decide (role ≠ hole))
    (fun event active => by rw [active])
  rw [projected]
  change Scoped.Async.endpointMessages direction _
    (if decide (role ≠ hole) = true then endpointTrace role trace else []) =
      if role = hole then [] else Scoped.Async.endpointMessages direction _ (endpointTrace role trace)
  by_cases same : role = hole <;> simp [same, Scoped.Async.endpointMessages]

/-- If a balanced continuation still needs an action at a terminated
endpoint, replaying the peer actions reaches starvation or leaves an orphan.
The continuation only needs FIFO feasibility and the peers' local steps. -/
theorem terminated_endpoint_error_of_peer_continuation {hole : Fin n} {before : Types} {ends : Ends}
    {trace : List Fifo}
    (done : Local.Exposes (before.endpoints hole) .end)
    (queues : Run Cfsm.QueueStep trace before.queues Cfsm.emptyQueues)
    (peers : ∀ role, role ≠ hole →
      Run ActStep (endpointTrace role trace) (before.endpoints role) (ends role))
    (needsHole : ∃ event ∈ trace, event.subject = hole) :
    ∃ performed after, Run Scoped.Async.Configuration.step performed before after ∧ TypeError after := by
  have compatible : CompatibleQueues hole before.queues before.queues :=
    ⟨fun _ _ => List.prefix_refl _, fun _ _ _ => rfl⟩
  rcases replay_peers_or_starvation queues done compatible peers with failed | ⟨after, replay, stillDone⟩
  · exact failed
  obtain ⟨event, member, atHole⟩ := needsHole
  obtain ⟨direction, channel, message⟩ := event
  have expectedBalance : before.queues channel ++ Cfsm.channelMessages .send channel trace =
      Cfsm.channelMessages .receive channel trace := by
    have balanced := Cfsm.queue_balance id (fun moved => moved) queues channel
    simpa [Cfsm.emptyQueues] using balanced
  have actualBalance := Scoped.Async.Configuration.queue_balance replay channel
  cases direction with
  | send =>
    change channel.sender = hole at atHole
    have outside : channel.receiver ≠ hole := fun equal => channel.distinct (atHole.trans equal.symm)
    rw [messages_without_hole _ _ .send, messages_without_hole _ _ .receive] at actualBalance
    simp [atHole, outside] at actualBalance
    have sent : message ∈ Cfsm.channelMessages .send channel trace := by
      apply List.mem_filterMap.mpr
      exact ⟨⟨.send, channel, message⟩, member, by simp⟩
    have nonempty : (Cfsm.channelMessages .send channel trace).length > 0 :=
      List.length_pos_of_mem sent
    have beforeCount := congrArg List.length expectedBalance
    have afterCount := congrArg List.length actualBalance
    simp only [List.length_append] at beforeCount afterCount
    omega
  | receive =>
    change channel.receiver = hole at atHole
    have outside : channel.sender ≠ hole := fun equal => channel.distinct (equal.trans atHole.symm)
    rw [messages_without_hole _ _ .send, messages_without_hole _ _ .receive] at actualBalance
    simp [atHole, outside] at actualBalance
    have received : message ∈ Cfsm.channelMessages .receive channel trace := by
      apply List.mem_filterMap.mpr
      exact ⟨⟨.receive, channel, message⟩, member, by simp⟩
    refine ⟨_, after, replay, .orphan channel ?_ ?_⟩
    · rw [← actualBalance, expectedBalance]
      exact List.ne_nil_of_mem received
    · exact TypeMayAct.not_of_exposes_end (atHole.symm ▸ stillDone) .receive channel.sender

end Mpst.Process.Async
