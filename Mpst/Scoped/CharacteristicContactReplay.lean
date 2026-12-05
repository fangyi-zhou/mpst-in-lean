import Mpst.Scoped.CharacteristicRelayReplay

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "Types" => Async.Configuration n Label SortName
local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "L" => Async.Endpoint n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "Alt" => Scoped.Local.Alternative Label SortName L

private theorem peer_contact_at_boundary {hole active role : Fin n} {source : L}
    {direction : Direction} {first : Alt} {rest : List Alt} {state : Types}
    (different : hole ≠ active) (outside : role ≠ hole)
    (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source state.endpoints) :
    (role = active ∧ Local.Ready (state.endpoints role) (opposite direction) hole) ∨
      (role ≠ active ∧ ∃ peer, peer ≠ hole ∧ Local.Ready (state.endpoints role) .receive peer) := by
  have selected : Local.Step direction active first.label first.sorts source first.next :=
    Local.observes_step_iff.mp ⟨_, observed, .choose List.mem_cons_self⟩
  have peerProjection := projected role outside
  rw [characteristicEndpoint, ite_eq_right outside] at peerProjection
  by_cases acts : role = active
  · subst role
    have plan : characteristicPeerChoice hole active active direction =
        some ((opposite direction, hole), true, relayRing hole active) := by
      simp [characteristicPeerChoice, different.symm]
    obtain ⟨_, _, step⟩ := characteristicPeer_choice_step selected peerProjection plan
    exact .inl ⟨rfl, _, _, _, step⟩
  · obtain ⟨peer, remaining, front⟩ := relayRing_first_receive outside acts
    have plan : characteristicPeerChoice hole role active direction = some ((.receive, peer), false, remaining) := by
      simp [characteristicPeerChoice, outside, acts, front]
    obtain ⟨_, _, step⟩ := characteristicPeer_choice_step selected peerProjection plan
    exact .inr ⟨acts, peer, relayRing_sender_away different.symm front, _, _, _, step⟩

private theorem contact_uses_hole {hole active : Fin n} {different : hole ≠ active}
    {direction : Direction} {label : Label} {sorts : List SortName} {channel : Cfsm.Channel n}
    (fromPeer : channel.sender ≠ hole) (toPeer : channel.receiver ≠ hole) :
    channel ≠ (characteristicContact hole active different direction label sorts).channel := by
  intro same
  cases direction
  · exact fromPeer (congrArg Cfsm.Channel.sender same)
  · exact toPeer (congrArg Cfsm.Channel.receiver same)

private theorem peers_unchanged_during_hole_trace {hole : Fin n} {before after : Types} {trace : List Fifo}
    (run : Run Async.Configuration.step trace before after) (onlyHole : ∀ event ∈ trace, event.subject = hole) :
    (∀ role, role ≠ hole → after.endpoints role = before.endpoints role) ∧
    (∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      after.queues channel = before.queues channel) := by
  induction run with
  | empty => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @cons event initial middle final trace step _ ih =>
    obtain ⟨endpoints, queues⟩ := ih (fun event member => onlyHole event (List.mem_cons_of_mem _ member))
    have acts := onlyHole event List.mem_cons_self
    refine ⟨fun role outside => (endpoints role outside).trans (step.2.1 role (acts.symm ▸ outside)), ?_⟩
    intro channel fromPeer toPeer
    apply (queues channel fromPeer toPeer).trans
    apply step.2.2.2 channel
    intro same
    cases event with
    | mk direction active message =>
      change channel = active at same
      subst active
      cases direction
      · exact fromPeer acts
      · exact toPeer acts

private theorem at_boundary_some_peer_moves {run : Exec} {hole active : Fin n} {source : L}
    {direction : Direction} {first : Alt} {rest : List Alt}
    (different : hole ≠ active) (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source (run.states 0).endpoints) (fair : run.Fair)
    (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ time event, run.events time = some event ∧ event.subject ≠ hole := by
  have atActive : Local.Ready ((run.states 0).endpoints active) (opposite direction) hole := by
    rcases peer_contact_at_boundary different different.symm observed projected with ⟨_, ready⟩ | ⟨absent, _⟩
    · exact ready
    · exact (absent rfl).elim
  obtain ⟨label, sorts, next, ready⟩ := atActive
  cases direction with
  | send =>
    let channel : Cfsm.Channel n := ⟨hole, active, different⟩
    have waits : Local.Ready ((run.states 0).endpoints channel.receiver) .receive channel.sender :=
      ⟨label, sorts, next, ready⟩
    obtain ⟨time, _, message, fired⟩ := live.2 0 channel waits
    exact ⟨time, ⟨.receive, channel, message⟩, fired, different.symm⟩
  | receive =>
    let request := characteristicContact hole active different .receive label sorts
    obtain ⟨after, enabled⟩ := Async.Configuration.enabled_of_endpoint_step (event := request) ready
      (fun impossible => nomatch impossible)
    obtain ⟨time, _, event, fired, agrees, same, _⟩ := fair 0 request after enabled
    have acts : event.subject = active := by
      simp [Cfsm.Event.subject, agrees, same, request, characteristicContact, Async.Event.toCfsm,
        characteristicAction, characteristicChannel, opposite]
    exact ⟨time, event, fired, acts.symm ▸ different.symm⟩

private theorem fifo_event_eq {first second : Fifo}
    (direction : first.direction = second.direction) (channel : first.channel = second.channel)
    (message : first.message = second.message) : first = second := by
  cases first
  cases second
  cases direction
  cases channel
  cases message
  rfl

/-- The first peer action at a characteristic boundary is the active
peer's planned contact with the hole. Earlier actions belong to the
hole, and the relay channels are still empty immediately afterward. -/
theorem first_characteristic_contact {run : Exec} {hole active : Fin n} {source : L}
    {direction : Direction} {first : Alt} {rest : List Alt}
    (different : hole ≠ active) (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = []) (fair : run.Fair)
    (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ time label sorts, run.events time = some (characteristicContact hole active different direction label sorts) ∧
      (∀ event ∈ run.traceBefore time, event.subject = hole) ∧
      CharacteristicPeers hole source (run.states time).endpoints ∧
      ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
        (run.states (time + 1)).queues channel = [] := by
  classical
  obtain ⟨later, somePeer, emitted, moves⟩ := at_boundary_some_peer_moves different observed projected fair live
  cases found : run.nextSelected (fun event => event.subject ≠ hole) 0 with
  | none =>
    exact ((Cfsm.Execution.nextSelected_none_iff _ _ _).mp found later (Nat.zero_le _) somePeer emitted moves).elim
  | some selected =>
    obtain ⟨time, event⟩ := selected
    obtain ⟨_, fired, outside, earliest⟩ := Cfsm.Execution.nextSelected_spec found
    have onlyHole (earlier : Fifo) (member : earlier ∈ run.traceBefore time) : earlier.subject = hole := by
      obtain ⟨index, precedes, did⟩ := Cfsm.Execution.mem_traceBefore_iff.mp member
      exact Classical.byContradiction (fun away => earliest index (Nat.zero_le _) precedes earlier did away)
    obtain ⟨idle, queues⟩ := peers_unchanged_during_hole_trace (run.traceBefore_runs time) onlyHole
    have atBoundary : CharacteristicPeers hole source (run.states time).endpoints :=
      fun role away => (idle role away).symm ▸ projected role away
    have step := Cfsm.Execution.event_step fired
    have actual := step.1
    rcases peer_contact_at_boundary different outside observed atBoundary with ⟨acts, label, sorts, after, ready⟩ |
        ⟨_, peer, away, label, sorts, after, ready⟩
    · have kind := actual.direction_peer ready
      let expected := characteristicContact hole active different direction event.message.1 event.message.2
      have expectedDirection : expected.direction = opposite direction := by
        cases direction <;> rfl
      have directionEq := kind.1.trans expectedDirection.symm
      have sameChannel : event.channel = expected.channel :=
        congrArg Prod.snd (Cfsm.Event.key_of_subject_peer (second := expected) directionEq
          (acts.trans characteristicContact_subject.symm) (kind.2.trans characteristicContact_peer.symm))
      have messageEq : event.message = expected.message := by
        cases direction <;> rfl
      have same := fifo_event_eq directionEq sameChannel messageEq
      rw [same] at fired step
      refine ⟨time, _, _, fired, onlyHole, atBoundary, ?_⟩
      intro channel fromPeer toPeer
      rw [step.2.2.2 channel (contact_uses_hole fromPeer toPeer), queues channel fromPeer toPeer]
      exact empty channel fromPeer toPeer
    · obtain ⟨direction, senderPeer⟩ := actual.direction_peer ready
      have receiver : event.channel.receiver ≠ hole := by
        simpa only [Cfsm.Event.subject, direction] using outside
      have senderEq : event.channel.sender = peer := by simpa only [Async.peer, direction] using senderPeer
      have sender : event.channel.sender ≠ hole := senderEq.symm ▸ away
      have absent := (queues event.channel sender receiver).trans (empty event.channel sender receiver)
      have message : (run.states time).queues event.channel = event.message :: (run.states (time + 1)).queues event.channel := by
        simpa only [direction] using step.2.2.1
      rw [absent] at message
      cases message

private theorem unambiguous_after_local_run {before after : L}
    {trace : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (run : Run (fun action => Local.Step action.direction action.peer action.label action.sorts) trace before after)
    (unique : Local.Unambiguous before) : Local.Unambiguous after := by
  induction run with
  | empty => exact unique
  | cons step _ ih => exact ih (unique.step step)

/-- A live fair replacement run can be rescheduled to its next
characteristic boundary. Before the selected contact only the hole
acts. The relay then puts every peer at the same continuation,
regardless of which messages are buffered at the hole. -/
theorem fair_characteristic_contact_round {run : Exec} {hole active : Fin n} {source : L}
    {direction : Direction} {first : Alt} {rest : List Alt}
    (different : hole ≠ active) (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ (ordered : Exec) (next : L) (time : Nat) (label : Label) (sorts : List SortName),
      let prefixTrace := run.traceBefore time
      let contact := characteristicContact hole active different direction label sorts
      let relay := Async.rendezvousTrace ((relayRing hole active).map (relayMessage (SortName := SortName) label))
      let cut := time + 1 + relay.length
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
        Local.Step direction active label sorts source next ∧
        (∀ event ∈ prefixTrace, event.subject = hole) ∧
        ordered.traceBefore cut = prefixTrace ++ [contact] ++ relay ∧
        (ordered.traceBefore cut).length = cut ∧
        CharacteristicPeers hole next (ordered.states cut).endpoints ∧
        (ordered.states cut).endpoints hole = (run.states time).endpoints hole ∧
        (ordered.states cut).queues = (run.states (time + 1)).queues ∧
        ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
          (ordered.states cut).queues channel = [] := by
  obtain ⟨time, label, sorts, fired, onlyHole, boundary, stillEmpty⟩ :=
    first_characteristic_contact different observed projected empty fair live
  let tail := run.suffix (time + 1)
  have step := Cfsm.Execution.event_step fired
  have tailUnique (role : Fin n) (away : role ≠ hole) :
      Local.Unambiguous ((tail.states 0).endpoints role) :=
    unambiguous_after_local_run (Async.Configuration.endpoint_run (run.traceBefore_runs (time + 1)) role)
      (unique role away)
  obtain ⟨afterRelay, next, begins, relayFair, reordered, chosen, relayTrace, related, holeIdle, buffers⟩ :=
    fair_relay_after_characteristic_contact (run := tail) observed boundary step
      stillEmpty tailUnique (fair.suffix (time + 1))
  have front : run.traceBefore (time + 1) =
      run.traceBefore time ++ [characteristicContact hole active different direction label sorts] := by
    rw [Cfsm.Execution.traceBefore_succ, fired]
    rfl
  have length : (run.traceBefore (time + 1)).length = time + 1 := by
    rw [front, List.length_append, Cfsm.Execution.traceBefore_length_of_fired fired]
    rfl
  obtain ⟨ordered, starts, orderedFair, prefixTrace, sameTail, schedule⟩ :=
    Async.reschedule_suffix reordered begins relayFair length
  let relay := Async.rendezvousTrace ((relayRing hole active).map (relayMessage (SortName := SortName) label))
  have cut : ordered.states (time + 1 + relay.length) = afterRelay.states relay.length :=
    congrArg (fun execution : Exec => execution.states relay.length) sameTail
  have traceOrder : ordered.traceBefore (time + 1 + relay.length) =
      run.traceBefore time ++ [characteristicContact hole active different direction label sorts] ++ relay := by
    rw [Cfsm.Execution.traceBefore_add ordered (time + 1) relay.length, prefixTrace, sameTail, front, relayTrace]
  refine ⟨ordered, next, time, label, sorts, starts, orderedFair, schedule, chosen, onlyHole, traceOrder, ?_, ?_, ?_, ?_, ?_⟩
  · rw [traceOrder, ← front, List.length_append, length]
  · exact cut.symm ▸ related
  · rw [cut, holeIdle]
    exact step.2.1 hole (by simpa only [characteristicContact_subject] using different)
  · exact cut.symm ▸ buffers
  · intro channel fromPeer toPeer
    have same : (ordered.states (time + 1 + relay.length)).queues = (run.states (time + 1)).queues :=
      cut.symm ▸ buffers
    rw [same]
    exact stillEmpty channel fromPeer toPeer

end Mpst.Scoped.Global
