import Mpst.Process.Async.Preciseness.Characteristic
import Mpst.Process.Async.Pruning.AvoidingOutputPolicy
import Mpst.Process.Async.Preciseness.TerminatedReplay
import Mpst.Scoped.Characteristic.Replay.FifoTrace
import Mpst.Scoped.Characteristic.Absence
import Mpst.Scoped.Async.Subtyping.ChannelOrder

namespace Mpst.Process.Async

open Scoped (Local Global)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName

private theorem peer_exposes_end {hole role : Fin n} {tester endpoint : L}
    (done : Local.Exposes tester .end) (encoded : Global.characteristicPeer hole role tester = some endpoint) :
    Local.Exposes endpoint .end := by
  obtain ⟨head, exposed, visible⟩ := Global.characteristicPeer_end_head ⟨.end, done, rfl⟩ encoded
  cases head <;> simp [Local.headView] at visible
  exact exposed

private theorem peer_initial_action {hole role peer : Fin n} {tester endpoint : L}
    {direction : Direction} {label : Label} {sorts : List SortName} {first : L}
    {rest : Scoped.Branches (Direction × Fin n) Label SortName 0}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Scoped.Channel (Fin n))}
    (exposed : Local.Exposes tester (.branch (direction, peer) label sorts first rest))
    (encoded : Global.characteristicPeer hole role tester = some endpoint)
    (plan : Global.characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    ∃ next, Local.Step guard.1 guard.2 label (Global.characteristicPeerPayload keep sorts) endpoint next := by
  obtain ⟨⟨chosen, payload, next⟩, _, visible, signatures⟩ :=
    Global.characteristicPeer_choice_head ⟨_, exposed, rfl⟩ encoded plan
  have same : (chosen, payload) = (label, Global.characteristicPeerPayload keep sorts) :=
    (List.cons.inj signatures).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨next, Local.observes_step_iff.mp ⟨_, visible, .choose List.mem_cons_self⟩⟩

private theorem characteristic_peers_wait_on_output {hole peer : Fin n} {tester next : L}
    {label : Label} {sorts : List SortName} {endpoints : Ends}
    (different : hole ≠ peer) (projected : Global.CharacteristicPeers hole tester endpoints)
    (output : Local.Step .send peer label sorts tester next) :
    ∀ role, role ≠ hole → ∃ sender, Local.Ready (endpoints role) .receive sender ∧
      (sender = hole → role = peer) := by
  obtain ⟨_, exposed, choose⟩ := output.exposes
  cases choose with
  | select _ =>
    intro role outside
    have peerType := projected role outside
    simp only [Global.characteristicEndpoint, ite_eq_right outside] at peerType
    by_cases active : role = peer
    · subst role
      have plan : Global.characteristicPeerChoice hole peer peer .send =
          some ((.receive, hole), true, Global.relayRing hole peer) := by
        simp [Global.characteristicPeerChoice, different.symm, Global.opposite]
      obtain ⟨_, waits⟩ := peer_initial_action exposed peerType plan
      exact ⟨hole, ⟨_, _, _, waits⟩, fun _ => rfl⟩
    · obtain ⟨sender, remaining, front⟩ := Global.relayRing_first_receive outside active
      have plan : Global.characteristicPeerChoice hole role peer .send =
          some ((.receive, sender), false, remaining) := by
        simp [Global.characteristicPeerChoice, outside, active, front]
      obtain ⟨_, waits⟩ := peer_initial_action exposed peerType plan
      exact ⟨sender, ⟨_, _, _, waits⟩, fun same =>
        (Global.relayRing_sender_away different.symm front same).elim⟩

theorem characteristic_deadlock_with_pending_sends {hole active awaited : Fin n} {tester candidate next : L}
    {label : Label} {sorts : List SortName} {state : Types}
    (atHole : state.endpoints hole = candidate)
    (projected : Global.CharacteristicPeers hole tester state.endpoints)
    (different : hole ≠ active) (output : Local.Step .send active label sorts tester next)
    (input : Local.Ready candidate .receive awaited)
    (peerQueues : ∀ channel : Cfsm.Channel n, channel.receiver ≠ hole →
      (channel.sender ≠ hole ∨ channel.receiver = active) → state.queues channel = [])
    (inputQueue : ∀ channel : Cfsm.Channel n, channel.receiver = hole → channel.sender = awaited →
      state.queues channel = []) :
    TypeError state := by
  have peersWait := characteristic_peers_wait_on_output different projected output
  have awaits : Local.Ready (state.endpoints hole) .receive awaited := atHole.symm ▸ input
  refine .deadlock ?_ ⟨hole, awaited, awaits⟩ ?_
  · intro role
    by_cases isHole : role = hole
    · subst role
      exact .inr ⟨awaited, awaits⟩
    · obtain ⟨sender, waiting, _⟩ := peersWait role isHole
      exact .inr ⟨sender, waiting⟩
  · intro channel waits
    by_cases isHole : channel.receiver = hole
    · obtain ⟨_, _, _, actual⟩ := waits
      rw [isHole] at actual
      obtain ⟨_, _, _, planned⟩ := awaits
      exact inputQueue channel isHole (actual.direction_peer planned).2
    · obtain ⟨sender, ⟨_, _, _, expected⟩, whenFromHole⟩ := peersWait channel.receiver isHole
      obtain ⟨_, _, _, actual⟩ := waits
      have sameSender := (actual.direction_peer expected).2
      by_cases fromHole : channel.sender = hole
      · exact peerQueues channel isHole (.inr (whenFromHole (sameSender.symm.trans fromHole)))
      · exact peerQueues channel isHole (.inl fromHole)

/-- When the tester needs an output and the candidate is awaiting an
input, all peers are waiting. The candidate can have other queued inputs. -/
theorem characteristic_deadlock_input_output {hole active awaited : Fin n} {tester candidate next : L}
    {label : Label} {sorts : List SortName} {state : Types}
    (atHole : state.endpoints hole = candidate)
    (projected : Global.CharacteristicPeers hole tester state.endpoints)
    (different : hole ≠ active) (output : Local.Step .send active label sorts tester next)
    (input : Local.Ready candidate .receive awaited)
    (peerQueues : ∀ channel : Cfsm.Channel n, channel.receiver ≠ hole → state.queues channel = [])
    (inputQueue : ∀ channel : Cfsm.Channel n, channel.receiver = hole → channel.sender = awaited →
      state.queues channel = []) :
    TypeError state :=
  characteristic_deadlock_with_pending_sends atHole projected different output input
    (fun channel outside _ => peerQueues channel outside) inputQueue

private theorem send_to_ended {source : Types} {channel : Cfsm.Channel n}
    {label : Label} {sorts : List SortName} {next : L}
    (sending : Local.Step .send channel.receiver label sorts (source.endpoints channel.sender) next)
    (done : Local.Exposes (source.endpoints channel.receiver) .end) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace source after ∧ TypeError after := by
  let event : Fifo := ⟨.send, channel, (label, sorts)⟩
  obtain ⟨after, moved⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := event)
    sending (fun impossible => nomatch impossible)
  have queued : after.queues channel = source.queues channel ++ [(label, sorts)] := moved.2.2.1
  have ended := moved.2.1 channel.receiver channel.distinct.symm
  exact ⟨[event], after, .cons moved .empty,
    .orphan channel (by rw [queued]; simp) (TypeMayAct.not_of_exposes_end (ended.symm ▸ done) _ _)⟩

/-- If the candidate has terminated and the tester still has an action,
the characteristic peers either deadlock or send an orphan message. -/
theorem characteristic_failure_candidate_ended {hole : Fin n} {tester candidate : L} {endpoints : Ends}
    (atHole : endpoints hole = candidate) (projected : Global.CharacteristicPeers hole tester endpoints)
    (done : Local.Exposes candidate .end)
    (validPeers : Global.peersDistinct hole tester) (active : ∃ direction peer, Local.Ready tester direction peer) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  obtain ⟨direction, peer, label, sorts, next, move⟩ := active
  have distinct := (Global.peersDistinct_step validPeers move).1
  obtain ⟨_, exposed, choose⟩ := move.exposes
  cases choose with
  | @select _ firstLabel firstSorts first rest selection =>
    have atPeer := projected peer distinct.symm
    simp only [Global.characteristicEndpoint, ite_eq_right distinct.symm] at atPeer
    have holeDone : Local.Exposes (endpoints hole) .end := atHole.symm ▸ done
    cases direction with
    | send =>
      have waits := characteristic_peers_wait_on_output distinct projected move
      obtain ⟨sender, ready, _⟩ := waits peer distinct.symm
      refine ⟨[], .initial endpoints, .empty, .deadlock (fun role => ?_)
        ⟨peer, sender, ready⟩ (fun _ _ => rfl)⟩
      by_cases here : role = hole
      · subst role
        exact .inl holeDone
      · obtain ⟨other, waiting, _⟩ := waits role here
        exact .inr ⟨other, waiting⟩
    | receive =>
      have plan : Global.characteristicPeerChoice hole peer peer .receive =
          some ((.send, hole), true, Global.relayRing hole peer) := by
        simp [Global.characteristicPeerChoice, distinct.symm, Global.opposite]
      obtain ⟨_, send⟩ := peer_initial_action exposed atPeer plan
      exact send_to_ended (source := .initial endpoints) (channel := ⟨peer, hole, distinct.symm⟩)
        send holeDone

/-- If the tester has terminated and the candidate still has an action,
the candidate either sends an orphan or waits for a terminated peer. -/
theorem characteristic_failure_tester_ended {hole : Fin n} {tester candidate : L} {endpoints : Ends}
    (atHole : endpoints hole = candidate) (projected : Global.CharacteristicPeers hole tester endpoints)
    (done : Local.Exposes tester .end)
    (validPeers : Global.peersDistinct hole candidate) (active : ∃ direction peer, Local.Ready candidate direction peer) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  obtain ⟨direction, peer, label, sorts, next, move⟩ := active
  have distinct := (Global.peersDistinct_step validPeers move).1
  have atPeer := projected peer distinct.symm
  simp only [Global.characteristicEndpoint, ite_eq_right distinct.symm] at atPeer
  have peerDone := peer_exposes_end done atPeer
  cases direction with
  | send =>
    exact send_to_ended (source := .initial endpoints) (channel := ⟨hole, peer, distinct⟩)
      (atHole.symm ▸ move) peerDone
  | receive =>
    have waiting : Local.Ready (endpoints hole) .receive peer := ⟨_, _, _, atHole.symm ▸ move⟩
    exact ⟨[], .initial endpoints, .empty, .starvation ⟨peer, hole, distinct.symm⟩ waiting rfl
      (TypeMayAct.not_of_exposes_end peerDone _ _)⟩

private theorem send_to_refusing_peer {source : Types} {channel : Cfsm.Channel n}
    {label : Label} {sorts : List SortName} {next : L}
    (sending : Local.Step .send channel.receiver label sorts (source.endpoints channel.sender) next)
    (waiting : TypeWaitsFor source channel) (empty : source.queues channel = [])
    (refused : ∀ next, ¬ Local.Step .receive channel.sender label sorts (source.endpoints channel.receiver) next) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace source after ∧ TypeError after := by
  let event : Fifo := ⟨.send, channel, (label, sorts)⟩
  obtain ⟨after, moved⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := event)
    sending (fun impossible => nomatch impossible)
  have queued : after.queues channel = source.queues channel ++ [(label, sorts)] := moved.2.2.1
  have idle := moved.2.1 channel.receiver channel.distinct.symm
  refine ⟨[event], after, .cons moved .empty, ?_⟩
  refine .mismatch channel label sorts [] ?_ ?_ ?_
  · simpa only [empty, List.nil_append] using queued
  · change Local.Ready (after.endpoints channel.receiver) .receive channel.sender
    rw [idle]
    exact waiting
  · simpa only [idle] using refused

private theorem refuses_absent_signature {endpoint : L} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName}
    {first : Scoped.Local.Alternative Label SortName L} {rest : List (Scoped.Local.Alternative Label SortName L)}
    (head : Local.observes endpoint (.choice direction peer first rest))
    (missing : (label, sorts) ∉ (first :: rest).map Global.signature) :
    ∀ next, ¬ Local.Step direction peer label sorts endpoint next := by
  intro next moved
  obtain ⟨_, exposed, step⟩ := Local.observes_step_iff.mpr moved
  have same := Local.observes_functional exposed head
  rw [same] at step
  cases step with
  | choose offered => exact missing (List.mem_map_of_mem offered)

/-- Sending a signature outside the expected output menu leaves an
unacceptable message at the active peer's FIFO head. -/
theorem characteristic_failure_output_signature {hole peer : Fin n} {tester candidate : L}
    {endpoints : Ends} {label : Label} {sorts : List SortName} {next : L}
    {first : Scoped.Local.Alternative Label SortName L} {rest : List (Scoped.Local.Alternative Label SortName L)}
    (different : hole ≠ peer) (atHole : endpoints hole = candidate)
    (projected : Global.CharacteristicPeers hole tester endpoints)
    (observed : Local.observes tester (.choice .send peer first rest))
    (sending : Local.Step .send peer label sorts candidate next)
    (missing : (label, sorts) ∉ (first :: rest).map Global.signature) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  have atPeer := projected peer different.symm
  simp only [Global.characteristicEndpoint, ite_eq_right different.symm] at atPeer
  have planned : Global.characteristicPeerChoice hole peer peer .send =
      some ((.receive, hole), true, Global.relayRing hole peer) := by
    simp [Global.characteristicPeerChoice, different.symm, Global.opposite]
  obtain ⟨input, inputs, ready, same⟩ := Global.characteristicPeer_choice_head observed atPeer planned
  have waiting : Local.Ready (endpoints peer) .receive hole :=
    ⟨input.label, input.sorts, input.next, Local.observes_step_iff.mp ⟨_, ready, by
      cases input
      exact .choose List.mem_cons_self⟩⟩
  have absent : (label, sorts) ∉ (input :: inputs).map Global.signature := by
    rw [same]
    exact missing
  exact send_to_refusing_peer (source := .initial endpoints) (channel := ⟨hole, peer, different⟩)
    (show Local.Step .send peer label sorts (endpoints hole) next from atHole.symm ▸ sending)
    waiting rfl (refuses_absent_signature ready absent)

/-- A tester input missing from the candidate's receive menu can be sent
by the active characteristic peer and rejected at the hole. -/
theorem characteristic_failure_input_signature {hole peer : Fin n} {tester candidate : L}
    {endpoints : Ends} {label : Label} {sorts : List SortName}
    {first : Scoped.Local.Alternative Label SortName L} {rest : List (Scoped.Local.Alternative Label SortName L)}
    (different : hole ≠ peer) (atHole : endpoints hole = candidate)
    (projected : Global.CharacteristicPeers hole tester endpoints)
    (observed : Local.observes tester (.choice .receive peer first rest))
    (offered : (label, sorts) ∈ (first :: rest).map Global.signature)
    (waiting : Local.Ready candidate .receive peer)
    (refused : ∀ next, ¬ Local.Step .receive peer label sorts candidate next) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  have atPeer := projected peer different.symm
  simp only [Global.characteristicEndpoint, ite_eq_right different.symm] at atPeer
  have planned : Global.characteristicPeerChoice hole peer peer .receive =
      some ((.send, hole), true, Global.relayRing hole peer) := by
    simp [Global.characteristicPeerChoice, different.symm, Global.opposite]
  obtain ⟨output, outputs, visible, same⟩ := Global.characteristicPeer_choice_head observed atPeer planned
  have available : (label, sorts) ∈ (output :: outputs).map Global.signature := by
    rw [same]
    exact offered
  obtain ⟨⟨chosen, payload, next⟩, member, signature⟩ := List.mem_map.mp available
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (chosen, payload) = (label, sorts) from signature)
  have sending := Local.observes_step_iff.mp ⟨_, visible, Local.Head.Step.choose member⟩
  exact send_to_refusing_peer (source := .initial endpoints) (channel := ⟨peer, hole, different.symm⟩) sending
    (show Local.Ready (endpoints hole) .receive peer from atHole.symm ▸ waiting) rfl
    (show ∀ next, ¬ Local.Step .receive peer chosen payload (endpoints hole) next from atHole.symm ▸ refused)

end Mpst.Process.Async
