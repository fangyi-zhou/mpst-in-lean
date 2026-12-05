import Mpst.Scoped.AsyncFairRendezvous
import Mpst.Scoped.CharacteristicRounds

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Ends" => Async.Endpoints n Label SortName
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

end Mpst.Scoped.Global
