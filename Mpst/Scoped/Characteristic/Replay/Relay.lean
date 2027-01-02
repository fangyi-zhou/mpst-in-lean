import Mpst.Scoped.Async.Execution.FairRendezvous
import Mpst.Scoped.Characteristic.Boundary
import Mpst.Scoped.Characteristic.Replay.FifoTrace

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Ends" => Async.Endpoints n Label SortName
local notation "Types" => Async.Configuration n Label SortName
local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))

/-- Each peer either knows the selected relay label or can learn it on
its first receive. Both cases continue to the designated peer endpoint. -/
def RelayReady (hole : Fin n) (channels : List (Channel (Fin n))) (label : Label)
    (endpoints targets : Ends) : Prop :=
  ∀ role, role ≠ hole →
    endpoints role = relayLocal role channels label (targets role) ∨
      ∃ peer remaining, relayFront role channels = some ((.receive, peer), remaining) ∧
        Local.Step .receive peer label [] (endpoints role) (relayLocal role remaining label (targets role))

/-- After the round's label is known, relay messages can be scheduled as
a prefix of a fair run. Peers may still be waiting for their first relay
notification. The hole and every queue are unchanged at the relay cut. -/
theorem fair_ready_relay {run : Exec} {hole : Fin n}
    (channels : List (Channel (Fin n))) (label : Label) (targets : Ends)
    (outside : ∀ channel ∈ channels, channel.sender ≠ hole ∧ channel.receiver ≠ hole)
    (empty : ∀ (channel : Cfsm.Channel n), channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (ready : RelayReady hole channels label (run.states 0).endpoints targets) (fair : run.Fair) :
    ∃ ordered : Exec,
      let trace := Async.rendezvousTrace (channels.map (relayMessage (SortName := SortName) label))
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
        ordered.traceBefore trace.length = trace ∧
        (∀ role, role ≠ hole → (ordered.states trace.length).endpoints role = targets role) ∧
        (ordered.states trace.length).endpoints hole = (run.states 0).endpoints hole ∧
        (ordered.states trace.length).queues = (run.states 0).queues := by
  induction channels generalizing run with
  | nil =>
    refine ⟨run, rfl, fair, Async.Reschedules.refl run, rfl, ?_, rfl, rfl⟩
    intro role away
    rcases ready role away with arrives | ⟨_, _, impossible, _⟩
    · exact arrives
    · cases impossible
  | cons first rest ih =>
    obtain ⟨senderAway, receiverAway⟩ := outside first List.mem_cons_self
    let channel : Cfsm.Channel n := ⟨first.sender, first.receiver, first.distinct⟩
    let afterSender := relayLocal first.sender rest label (targets first.sender)
    let afterReceiver := relayLocal first.receiver rest label (targets first.receiver)
    have senderHead : (run.states 0).endpoints first.sender =
        .branch (.send, first.receiver) label [] afterSender .nil := by
      rcases ready first.sender senderAway with knows | ⟨peer, remaining, firstReceive, _⟩
      · simpa [relayLocal, afterSender] using knows
      · simp [relayFront] at firstReceive
    have send : Local.Step .send first.receiver label [] ((run.states 0).endpoints first.sender) afterSender :=
      senderHead.symm ▸ Local.Step.selectHead
    have fixed {name : Label} {sorts : List SortName} {target : L}
        (step : Local.Step .send first.receiver name sorts ((run.states 0).endpoints first.sender) target) :
        (name, sorts) = (label, []) := by
      rw [senderHead] at step
      cases step with
      | selectHead => rfl
      | selectTail member => cases member
    have receive : Local.Step .receive first.sender label [] ((run.states 0).endpoints first.receiver) afterReceiver := by
      rcases ready first.receiver receiverAway with knows | ⟨peer, remaining, firstReceive, reads⟩
      · rw [knows]
        simpa [relayLocal, first.distinct.symm, afterReceiver] using
          (Local.Step.selectHead : Local.Step .receive first.sender label []
            (.branch (.receive, first.sender) label [] afterReceiver .nil) afterReceiver)
      · simp [relayFront, first.distinct.symm] at firstReceive
        obtain ⟨rfl, rfl⟩ := firstReceive
        exact reads
    obtain ⟨opened, begins, openedFair, opens, sent, consumed, atSender, atReceiver, untouched, queues⟩ :=
      Async.fair_rendezvous_of_fixed_send channel (label, []) fair (empty channel senderAway receiverAway)
        (unique first.sender senderAway) (unique first.receiver receiverAway) send fixed receive
    let tail := opened.suffix 2
    have tailReady : RelayReady hole rest label (tail.states 0).endpoints targets := by
      intro role away
      rw [show tail.states 0 = opened.states 2 from rfl]
      by_cases isSender : role = first.sender
      · subst role
        exact .inl atSender
      · by_cases isReceiver : role = first.receiver
        · subst role
          exact .inl atReceiver
        · rw [untouched role isSender isReceiver]
          rcases ready role away with waits | ⟨peer, remaining, front, reads⟩
          · left
            simpa [relayLocal, isSender, isReceiver] using waits
          · exact .inr ⟨peer, remaining, by simpa [relayFront, isSender, isReceiver] using front, reads⟩
    have tailUnique (role : Fin n) (away : role ≠ hole) :
        Local.Unambiguous ((tail.states 0).endpoints role) := by
      change Local.Unambiguous ((opened.states 2).endpoints role)
      by_cases isSender : role = first.sender
      · subst role
        rw [atSender]
        exact (unique first.sender senderAway).step send
      · by_cases isReceiver : role = first.receiver
        · subst role
          rw [atReceiver]
          exact (unique first.receiver receiverAway).step receive
        · rw [untouched role isSender isReceiver]
          exact unique role away
    obtain ⟨replayed, tailStarts, replayFair, secondSchedule, relayTrace, atTargets, holeIdle, sameQueues⟩ :=
      ih (run := tail) (fun channel member => outside channel (List.mem_cons_of_mem _ member))
        (fun channel fromPeer toPeer => congrFun queues channel ▸ empty channel fromPeer toPeer)
        tailUnique tailReady (openedFair.suffix 2)
    let pair := Async.rendezvousTrace [relayMessage (SortName := SortName) label first]
    have firstTrace : opened.traceBefore 2 = pair := Async.trace_before_rendezvous sent consumed
    obtain ⟨ordered, starts, orderedFair, firstAgrees, tailAgrees, preserves⟩ :=
      Async.reschedule_suffix secondSchedule tailStarts replayFair (by rw [firstTrace]; rfl)
    let trace := Async.rendezvousTrace (rest.map (relayMessage (SortName := SortName) label))
    have full : Async.rendezvousTrace ((first :: rest).map (relayMessage (SortName := SortName) label)) =
        pair ++ trace := rfl
    have length : (Async.rendezvousTrace ((first :: rest).map (relayMessage (SortName := SortName) label))).length =
        2 + trace.length := by rw [full, List.length_append]; rfl
    have cut : ordered.states (2 + trace.length) = replayed.states trace.length :=
      congrArg (fun schedule : Exec => schedule.states trace.length) tailAgrees
    refine ⟨ordered, starts.trans begins, orderedFair, preserves.trans opens, ?_, ?_, ?_, ?_⟩
    · rw [length, Cfsm.Execution.traceBefore_add ordered 2 trace.length, firstAgrees, firstTrace, tailAgrees,
        relayTrace, full]
    · rw [length, cut]
      exact atTargets
    · rw [length, cut, holeIdle]
      exact untouched hole senderAway.symm receiverAway.symm
    · rw [length, cut, sameQueues]
      exact queues

/-- The peer's side of its first communication with the hole in a
characteristic round. The hole's side can take place at another time. -/
def characteristicContact (hole active : Fin n) (different : hole ≠ active)
    (direction : Direction) (label : Label) (sorts : List SortName) : Fifo :=
  Async.Event.toCfsm ⟨opposite direction, characteristicAction hole direction active different label sorts⟩

@[simp] theorem characteristicContact_subject {hole active : Fin n} {different : hole ≠ active}
    {direction : Direction} {label : Label} {sorts : List SortName} :
    (characteristicContact hole active different direction label sorts).subject = active := by
  cases direction <;> rfl

@[simp] theorem characteristicContact_peer {hole active : Fin n} {different : hole ≠ active}
    {direction : Direction} {label : Label} {sorts : List SortName} :
    Async.peer (characteristicContact hole active different direction label sorts) = hole := by
  cases direction <;> rfl

/-- The active peer's contact determines a tester branch and puts all
peers in a state ready to relay that label. The hole's control is
arbitrary and may have anticipated other actions. -/
theorem relay_ready_after_characteristic_contact {hole active : Fin n} {different : hole ≠ active}
    {source : L} {direction : Direction} {label : Label} {sorts : List SortName}
    {first : Scoped.Local.Alternative Label SortName L} {rest : List (Scoped.Local.Alternative Label SortName L)}
    {before after : Types} (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source before.endpoints)
    (contact : Async.Configuration.step (characteristicContact hole active different direction label sorts)
      before after) :
    ∃ (next : L) (targets : Ends), Local.Step direction active label sorts source next ∧
      CharacteristicPeers hole next targets ∧
      RelayReady hole (relayRing hole active) label after.endpoints targets := by
  have activePlan : characteristicPeerChoice hole active active direction =
      some ((opposite direction, hole), true, relayRing hole active) := by
    simp [characteristicPeerChoice, different.symm]
  have activeProjection := projected active different.symm
  rw [characteristicEndpoint, ite_eq_right different.symm] at activeProjection
  have activeMove : Local.Step (opposite direction) hole label sorts
      (before.endpoints active) (after.endpoints active) := by
    cases direction <;> exact contact.1
  obtain ⟨selectedSorts, next, projectedActive, selected, sameSorts, activeNext, activeRelay⟩ :=
    characteristicPeer_step_reflects_choice observed activeProjection activePlan activeMove
  change sorts = selectedSorts at sameSorts
  subst selectedSorts
  classical
  have continues (role : Fin n) :
      ∃ target : L, (role ≠ hole → characteristicEndpoint hole role next = some target) ∧
        (role ≠ hole →
          after.endpoints role = relayLocal role (relayRing hole active) label target ∨
            ∃ peer remaining, relayFront role (relayRing hole active) = some ((.receive, peer), remaining) ∧
              Local.Step .receive peer label [] (after.endpoints role) (relayLocal role remaining label target)) := by
    by_cases atHole : role = hole
    · exact ⟨.end, fun away => (away atHole).elim, fun away => (away atHole).elim⟩
    · by_cases acts : role = active
      · subst role
        exact ⟨projectedActive, fun _ => by simpa [characteristicEndpoint, different.symm] using activeNext,
          fun _ => .inl activeRelay⟩
      · obtain ⟨peer, remaining, front⟩ := relayRing_first_receive atHole acts
        have passivePlan : characteristicPeerChoice hole role active direction =
            some ((.receive, peer), false, remaining) := by
          simp [characteristicPeerChoice, atHole, acts, front]
        have passiveProjection := projected role atHole
        rw [characteristicEndpoint, ite_eq_right atHole] at passiveProjection
        obtain ⟨target, encoded, waits⟩ := characteristicPeer_choice_step selected passiveProjection passivePlan
        refine ⟨target, fun _ => by simpa [characteristicEndpoint, atHole] using encoded, fun _ => .inr
          ⟨peer, remaining, front, ?_⟩⟩
        rw [contact.2.1 role (by simpa only [characteristicContact_subject] using acts)]
        exact waits
  let targets (role : Fin n) := (continues role).choose
  exact ⟨next, targets, selected, fun role => (continues role).choose_spec.1,
    fun role => (continues role).choose_spec.2⟩

/-- Once the active peer has contacted the hole, its relay can be
completed first in a fair rescheduling. At the cut all peers project
the same selected continuation. The hole's state and buffers are kept. -/
theorem fair_relay_after_characteristic_contact {run : Exec} {hole active : Fin n} {different : hole ≠ active}
    {source : L} {direction : Direction} {label : Label} {sorts : List SortName}
    {first : Scoped.Local.Alternative Label SortName L} {rest : List (Scoped.Local.Alternative Label SortName L)}
    {before : Types} (observed : Local.observes source (.choice direction active first rest))
    (projected : CharacteristicPeers hole source before.endpoints)
    (contact : Async.Configuration.step (characteristicContact hole active different direction label sorts)
      before (run.states 0))
    (empty : ∀ (channel : Cfsm.Channel n), channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role)) (fair : run.Fair) :
    ∃ ordered : Exec, ∃ next : L,
      let trace := Async.rendezvousTrace ((relayRing hole active).map (relayMessage (SortName := SortName) label))
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
        Local.Step direction active label sorts source next ∧ ordered.traceBefore trace.length = trace ∧
        CharacteristicPeers hole next (ordered.states trace.length).endpoints ∧
        (ordered.states trace.length).endpoints hole = (run.states 0).endpoints hole ∧
        (ordered.states trace.length).queues = (run.states 0).queues := by
  obtain ⟨next, targets, selected, related, relay⟩ :=
    relay_ready_after_characteristic_contact observed projected contact
  obtain ⟨ordered, starts, orderedFair, reorders, performed, atTargets, idle, queues⟩ :=
    fair_ready_relay (relayRing hole active) label targets
      (fun _ member => relayRing_avoids different.symm member) empty unique relay fair
  exact ⟨ordered, next, starts, orderedFair, reorders, selected, performed,
    fun role outside => (atTargets role outside).symm ▸ related role outside, idle, queues⟩

end Mpst.Scoped.Global
