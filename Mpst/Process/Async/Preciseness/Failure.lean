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

private theorem characteristic_deadlock_with_pending_sends {hole active awaited : Fin n} {tester candidate next : L}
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

private theorem exists_error_replacement_from_characteristic_pruned_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester expected candidate : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ (trace : List Fifo) (after : Types) (policy : Ends),
        Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧
        (∀ role, policy role = after.endpoints role ∨ OutputPruning (after.endpoints role) (policy role)) ∧
        TypeError ⟨policy, after.queues⟩) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testerValid.2.2
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Global.characteristic_configuration encoded testerValid.1 testerValid.2.1
  let original := replaceEndpoint (.initial endpoints) hole expected
  let replaced := replaceEndpoint original hole candidate
  have atHole : replaced.endpoints hole = candidate := by simp [replaced, replaceEndpoint]
  have peers : Global.CharacteristicPeers hole tester replaced.endpoints := by
    intro role outside
    simpa [replaced, original, replaceEndpoint, outside, Scoped.Async.Configuration.initial] using projected role
  obtain ⟨trace, after, policy, run, pruned, failed⟩ := fails replaced.endpoints atHole peers
  obtain ⟨valid, live⟩ := characteristic_fifo_environment encoded testerValid.1 testerValid.2.1 testerValid.2.2
    expectedValid refines projected aligned
  obtain ⟨context, program, atContext, accepted, typed, reachesError⟩ :=
    exists_error_replacement_of_pruned_type_run value (hole := hole) (original := original) valid live
      (fun _ _ => rfl) run policy pruned failed
  have noQueues : defaultQueues value original = Cfsm.emptyQueues := rfl
  have originalAtHole : original.endpoints hole = expected := by simp [original, replaceEndpoint]
  rw [noQueues, originalAtHole] at accepted
  rw [noQueues] at reachesError
  exact ⟨context, program, atContext, accepted, typed, reachesError⟩

private theorem exists_error_replacement_from_characteristic_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester expected candidate : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_pruned_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, after, run, failed⟩ := fails endpoints atHole projected
  exact ⟨trace, after, after.endpoints, run, fun _ => .inl rfl, failed⟩

private theorem exists_error_replacement_after_characteristic_replay [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (replay : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ (next : Ends) (fifo : List Fifo),
        next hole = candidateNext ∧ Global.CharacteristicPeers hole testerNext next ∧
        Run Scoped.Async.Configuration.step fifo (.initial endpoints) (.initial next))
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨boundary, _, atBoundary, boundaryPeers, prior⟩ := replay endpoints atHole projected
  obtain ⟨suffix, after, rest, failed⟩ := fails boundary atBoundary boundaryPeers
  exact ⟨_, after, prior.append rest, failed⟩

/-- A fully matched tester prefix can use anticipated actions. Any
error reachable from its completed round boundary distinguishes the
candidate in a context that accepts the expected type. -/
theorem exists_error_replacement_after_completed_match [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) [])
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected =>
      Global.characteristic_fifo_completed_match testerValid.2.2 atHole projected testRun ownRun matched) fails

/-- An error from a characteristic round boundary after a shared prefix
yields an erroneous typed replacement in a context that accepts the
original expected type. The tester may be an input pruning of that type. -/
theorem exists_error_replacement_after_characteristic_prefix [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep trace tester testerNext)
    (ownRun : Run Global.localStep trace candidate candidateNext)
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected => Global.characteristic_fifo_prefix testerValid.2.2 atHole projected testRun ownRun) fails

private theorem peers_distinct_after_local_run {hole : Fin n} {before after : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (moves : Run Global.localStep trace before after) (valid : Global.peersDistinct hole before) :
    Global.peersDistinct hole after := by
  induction moves with
  | empty => exact valid
  | cons front _ ih => exact ih (Global.peersDistinct_step valid front).2

private theorem termination_failure_at_boundary {hole : Fin n} {tester candidate : L} {endpoints : Ends}
    (atHole : endpoints hole = candidate) (projected : Global.CharacteristicPeers hole tester endpoints)
    (testerPeers : Global.peersDistinct hole tester) (candidatePeers : Global.peersDistinct hole candidate)
    (unequal : (Local.Exposes candidate .end ∧ ∃ direction peer, Local.Ready tester direction peer) ∨
      (Local.Exposes tester .end ∧ ∃ direction peer, Local.Ready candidate direction peer)) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  rcases unequal with ⟨done, active⟩ | ⟨done, active⟩
  · exact characteristic_failure_candidate_ended atHole projected done testerPeers active
  · exact characteristic_failure_tester_ended atHole projected done candidatePeers active

/-- Unequal termination after a complete finite block related by SISO
refinement has a distinguishing FIFO context. -/
theorem exists_error_replacement_of_termination_after_finite_refinement [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (related : Scoped.Local.Async.Refines
      (Scoped.Local.Async.Path.prepend (performed.map Global.LocalAction.toAsyncAction) .end)
      (Scoped.Local.Async.Path.prepend (tested.map Global.LocalAction.toAsyncAction) .end))
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_completed_match value testerValid expectedValid refines
    testRun ownRun related.matches_finite
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after a shared prefix has a distinguishing FIFO
context, in both directions. -/
theorem exists_error_replacement_of_termination_at_prefix [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep trace tester testerNext)
    (ownRun : Run Global.localStep trace candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_characteristic_prefix value testerValid expectedValid refines testRun ownRun
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after one legal SISO anticipation has a
distinguishing FIFO context. -/
theorem exists_error_replacement_of_termination_after_anticipation [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext : L} {label : Label} {sorts : List SortName}
    {skipped : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (canCross : ∀ action ∈ skipped, (Global.LocalAction.toAsyncAction (direction, peer, label, sorts)).CanOvertake
      action.toAsyncAction)
    (testRun : Run Global.localStep (skipped ++ [(direction, peer, label, sorts)]) tester testerNext)
    (ownRun : Run Global.localStep ((direction, peer, label, sorts) :: skipped) candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected =>
      Global.characteristic_fifo_anticipation testerValid.2.2 atHole projected canCross testRun ownRun)
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after one legally anticipated output has a
distinguishing FIFO context with the early send buffered across its prefix. -/
theorem exists_error_replacement_of_termination_after_anticipated_send [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n}
    {tester testerNext expected candidate candidateNext : L} {label : Label} {sorts : List SortName}
    {skipped : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (canCross : ∀ action ∈ skipped, action.1 = .receive ∨ peer ≠ action.2.1)
    (testRun : Run Global.localStep (skipped ++ [(.send, peer, label, sorts)]) tester testerNext)
    (ownRun : Run Global.localStep ((.send, peer, label, sorts) :: skipped) candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_of_termination_after_anticipation value testerValid expectedValid refines candidatePeers
    canCross testRun ownRun unequal

/-- If a replacement stops after anticipating an input, the first
overtaken input is an orphan. If the replacement instead waits on that
channel and refuses the queued signature, it is a head mismatch. -/
theorem exists_error_replacement_of_overtaken_input [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (refuses : Local.Exposes candidateNext .end ∨
      (Local.Ready candidateNext .receive prior.peer ∧
        ∀ next, ¬ Local.Step .receive prior.peer prior.label prior.sorts candidateNext next)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, cut, reached, atCut, channel, sender, receiver, tail, head⟩ :=
    Global.characteristic_fifo_overtaken_input_queued testerValid.2.2 atHole projected testRun ownRun
      matched reads legal
  refine ⟨trace, cut, reached, ?_⟩
  have same : cut.endpoints channel.receiver = candidateNext := receiver ▸ atCut
  rcases refuses with done | ⟨waiting, noStep⟩
  · refine .orphan channel (by rw [head]; exact List.cons_ne_nil _ _) ?_
    exact TypeMayAct.not_of_exposes_end (same.symm ▸ done) _ _
  · refine .mismatch channel prior.label prior.sorts tail head ?_ ?_
    · change Local.Ready (cut.endpoints channel.receiver) .receive channel.sender
      rwa [same, sender]
    · rwa [same, sender]

/-- An overtaken input becomes an orphan when the replacement implements
its continuation using an output pruning that omits that input channel. -/
theorem exists_error_replacement_of_lost_overtaken_input [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext policy : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (pruned : OutputPruning candidateNext policy)
    (omits : policy.AllGuards (· ≠ (.receive, prior.peer))) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_pruned_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, cut, reached, atCut, channel, sender, receiver, tail, head⟩ :=
    Global.characteristic_fifo_overtaken_input_queued testerValid.2.2 atHole projected testRun ownRun
      matched reads legal
  let policies (role : Fin n) := if role = hole then policy else cut.endpoints role
  refine ⟨trace, cut, policies, reached, ?_, .orphan channel ?_ ?_⟩
  · intro role
    by_cases active : role = hole
    · subst role
      exact .inr (by simpa [policies, atCut] using pruned)
    · exact .inl (by simp [policies, active])
  · change cut.queues channel ≠ []
    rw [head]
    exact List.cons_ne_nil _ _
  · change ¬ TypeMayAct (policies channel.receiver) .receive channel.sender
    rw [receiver, sender]
    simpa [policies] using TypeMayAct.not_of_allGuards omits

/-- An unfolded output pruning that omits the overtaken channel gives
an actual well-typed process that leaves the input orphaned. -/
theorem exists_error_replacement_of_lost_input_in_pruning [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    {tree : Scoped.Local.Async.Tree (Fin n) Label SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (pruned : Scoped.Local.Async.Prunes .send Local.observes candidateNext tree)
    (omits : tree.Avoids (fun direction peer => (direction, peer) = (.receive, prior.peer))) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨policy, selected, avoids⟩ := OutputPruning.exists_avoiding pruned omits
  exact exists_error_replacement_of_lost_overtaken_input value testerValid expectedValid refines
    testRun ownRun matched reads legal selected avoids

private theorem no_pending_inputs_from {peer : Fin n}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (avoids : ∀ action ∈ pending, action.peer ≠ peer) :
    Scoped.Async.endpointMessages .receive peer pending = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro signature present
  obtain ⟨action, member, kept⟩ := List.mem_filterMap.mp present
  simp [avoids action member] at kept

/-- A tester continuation that omits a direction on a channel cannot
supply its dual. After deferring pending inputs, the candidate either
sends an orphan or awaits a message that cannot arrive. -/
theorem exists_error_replacement_of_omitted_action [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive)
    (notQueued : direction = .receive → ∀ action ∈ pending, action.peer ≠ peer)
    (absent : testerNext.AllGuards (· ≠ (direction, peer)))
    (ready : Local.Ready candidateNext direction peer) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨fifo, after, reached, atCut, peers, queues⟩ :=
    Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected testRun ownRun matched deferred
  obtain ⟨label, sorts, next, step⟩ := ready
  have distinct := (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) step).1
  have placed := peers peer distinct.symm
  simp only [Global.characteristicEndpoint, ite_eq_right distinct.symm] at placed
  have peerAbsent := Global.characteristicPeer_avoids distinct.symm direction placed
    (peers_distinct_after_local_run testRun testerValid.2.2) absent
  cases direction with
  | send =>
    let channel : Cfsm.Channel n := ⟨hole, peer, distinct⟩
    let event : Fifo := ⟨.send, channel, (label, sorts)⟩
    obtain ⟨next, moved⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := event)
      (atCut.symm ▸ step : Local.Step .send peer label sorts (after.endpoints hole) next)
      (fun impossible => nomatch impossible)
    have sent : next.queues channel = after.queues channel ++ [(label, sorts)] := moved.2.2.1
    have idle := moved.2.1 peer distinct.symm
    refine ⟨fifo ++ [event], next, reached.append (.cons moved .empty), .orphan channel ?_ ?_⟩
    · rw [sent]
      simp
    · change ¬ TypeMayAct (next.endpoints peer) .receive hole
      rw [idle]
      exact TypeMayAct.not_of_allGuards peerAbsent
  | receive =>
    let channel : Cfsm.Channel n := ⟨peer, hole, distinct.symm⟩
    refine ⟨fifo, after, reached, .starvation channel ⟨label, sorts, next, atCut.symm ▸ step⟩ ?_ ?_⟩
    · have shape := queues channel
      simpa [channel, no_pending_inputs_from (notQueued rfl)] using shape
    · exact TypeMayAct.not_of_allGuards peerAbsent

/-- An exhausted tester with only deferred inputs left distinguishes
a candidate that tries an action beyond the matched tester trace. -/
theorem exists_error_replacement_of_terminal_right_ended_with_inputs [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext residual : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive)
    (legal : ∀ action ∈ pending,
      (⟨direction, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake action)
    (finished : Local.Exposes testerNext .end)
    (ready : Local.Step direction peer label sorts candidateNext residual) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  refine exists_error_replacement_of_omitted_action value testerValid expectedValid refines candidatePeers
    testRun ownRun matched deferred ?_
    (TypeMayAct.allGuards_of_not (TypeMayAct.not_of_exposes_end finished direction peer)) ⟨label, sorts, residual, ready⟩
  rintro rfl action present
  exact Ne.symm (legal action present).2

/-- An infinite sequence of inputs from other peers gives a starvation
witness when the tester continuation has that single maximal path. -/
theorem exists_error_replacement_of_absent_input_path [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n}
    {tester testerNext expected candidate candidateNext residual : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {path : Scoped.Local.Async.Path (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (guarded : testerNext.guarded) (distinct : testerNext.distinctLabels)
    (unique : ∀ other, Scoped.Local.Async.Follows Local.observes testerNext other → other = path)
    (absent : ∀ index, ∃ prior,
      (Scoped.Local.Async.Path.prepend pending path).atIndex index = some prior ∧
        (⟨.receive, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake prior)
    (ready : Local.Step .receive peer label sorts candidateNext residual) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  open Scoped.Local.Async in
  have seenOnlyOtherInputs (action : Action (Fin n) Label SortName)
      (seen : (Path.prepend pending path).Occurs (· = action)) :
      action.direction = .receive ∧ peer ≠ action.peer := by
    obtain ⟨index, _, selected, rfl⟩ := seen
    obtain ⟨prior, atIndex, legal⟩ := absent index
    obtain rfl := Option.some.inj (selected.symm.trans atIndex)
    exact legal
  have deferred (action : Scoped.Local.Async.Action (Fin n) Label SortName) (present : action ∈ pending) :=
    seenOnlyOtherInputs action (Scoped.Local.Async.Path.occurs_prepend.mpr (.inl ⟨action, present, rfl⟩))
  refine exists_error_replacement_of_omitted_action value testerValid expectedValid refines candidatePeers
    testRun ownRun matched (fun action member => (deferred action member).1)
    (fun _ action member => Ne.symm (deferred action member).2) ?_ ⟨label, sorts, residual, ready⟩
  apply Scoped.Local.Async.allGuards_of_maximal_paths guarded distinct
  intro other follows index action atIndex same
  rw [unique other follows] at atIndex
  have observed := seenOnlyOtherInputs action
    (Scoped.Local.Async.Path.occurs_prepend.mpr (.inr ⟨index, action, atIndex, rfl⟩))
  exact observed.2 (congrArg Prod.snd same).symm

private theorem first_output (trace : List (Scoped.Local.Async.Action (Fin n) Label SortName)) :
    (∀ action ∈ trace, action.direction = .receive) ∨
      ∃ inputs output remaining, trace = inputs ++ output :: remaining ∧ output.direction = .send ∧
        ∀ action ∈ inputs, action.direction = .receive := by
  induction trace with
  | nil => exact .inl (fun _ present => (List.not_mem_nil present).elim)
  | cons head rest ih =>
    cases direction : head.direction with
    | send => exact .inr ⟨[], head, rest, rfl, direction, fun _ present => (List.not_mem_nil present).elim⟩
    | receive =>
      rcases ih with onlyInputs | ⟨before, output, remaining, rfl, sends, onlyInputs⟩
      · exact .inl (fun action present => (List.mem_cons.mp present).elim
          (fun same => same.symm ▸ direction) (onlyInputs action))
      · refine .inr ⟨head :: before, output, remaining, rfl, sends, ?_⟩
        intro action present
        rcases List.mem_cons.mp present with rfl | later
        · exact direction
        · exact onlyInputs action later

/-- An incompatible pending tester input is at the head of its channel
once the peers have run up to the first pending output. The messages
from any earlier inputs on other channels stay queued. -/
theorem exists_error_replacement_of_input_mismatch_before_output [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {skipped later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (skipped ++ ⟨.receive, awaited, label, sorts⟩ :: later))
    (inputs : ∀ action ∈ skipped, action.direction = .receive)
    (otherPeers : ∀ action ∈ skipped, action.peer ≠ awaited)
    (waiting : Local.Ready candidateNext .receive awaited)
    (refused : ∀ next, ¬ Local.Step .receive awaited label sorts candidateNext next) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  have distinct : hole ≠ awaited := by
    obtain ⟨_, _, _, step⟩ := waiting
    exact (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) step).1
  let channel : Cfsm.Channel n := ⟨awaited, hole, distinct.symm⟩
  let incompatible : Scoped.Local.Async.Action (Fin n) Label SortName := ⟨.receive, awaited, label, sorts⟩
  have inputPrefix (more : List (Scoped.Local.Async.Action (Fin n) Label SortName))
      (allInputs : ∀ action ∈ more, action.direction = .receive) :
      ∀ action ∈ skipped ++ incompatible :: more, action.direction = .receive := by
    intro action appears
    rcases List.mem_append.mp appears with earlier | following
    · exact inputs action earlier
    · rcases List.mem_cons.mp following with rfl | later
      · rfl
      · exact allInputs action later
  have arrives : ∃ (fifo : List Fifo) (state : Types) (tail : List (Label × List SortName)),
      Run Scoped.Async.Configuration.step fifo (.initial endpoints) state ∧
      state.endpoints hole = candidateNext ∧ state.queues channel = (label, sorts) :: tail := by
    have queueHead (more : List (Scoped.Local.Async.Action (Fin n) Label SortName)) :
        Scoped.Async.endpointMessages .receive awaited (skipped ++ incompatible :: more) =
          (label, sorts) :: Scoped.Async.endpointMessages .receive awaited more := by
      have omitted := no_pending_inputs_from otherPeers
      unfold Scoped.Async.endpointMessages at omitted ⊢
      rw [List.filterMap_append, omitted]
      simp [incompatible]
    rcases first_output later with allInputs | ⟨more, output, remaining, length, sends, allInputs⟩
    · obtain ⟨fifo, state, reached, atCut, _, queued⟩ :=
        Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected
          testRun ownRun matched (inputPrefix later allInputs)
      refine ⟨fifo, state, Scoped.Async.endpointMessages .receive awaited later, reached, atCut, ?_⟩
      simpa only [queued channel, channel, ite_true, eq_self] using queueHead later
    · have newMatch : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
          (tested.map Global.LocalAction.toAsyncAction) ((skipped ++ incompatible :: more) ++ output :: remaining) := by
        simpa only [List.append_assoc, List.cons_append, ← length, incompatible] using matched
      obtain ⟨fifo, state, _, _, reached, atCut, _, _, _, queued⟩ :=
        Global.characteristic_fifo_before_pending_output testerValid.2.2 candidatePeers atHole projected
          testRun ownRun newMatch (inputPrefix more allInputs) sends
      refine ⟨fifo, state, Scoped.Async.endpointMessages .receive awaited more, reached, atCut, ?_⟩
      have available := queued channel (.inl distinct.symm)
      simpa only [available, channel, ite_true, eq_self] using queueHead more
  obtain ⟨fifo, state, tail, reached, atCut, queued⟩ := arrives
  exact ⟨fifo, state, reached, .mismatch channel label sorts tail queued
    (show Local.Ready (state.endpoints hole) .receive awaited from atCut.symm ▸ waiting)
    (show ∀ next, ¬ Local.Step .receive awaited label sorts (state.endpoints hole) next from atCut.symm ▸ refused)⟩

/-- A deferred tester input with an incompatible signature reaches the
head of the candidate's awaited channel. Earlier inputs can remain
queued from other peers. -/
theorem exists_error_replacement_of_deferred_input_mismatch [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {skipped later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (skipped ++ ⟨.receive, awaited, label, sorts⟩ :: later))
    (inputs : ∀ action ∈ skipped ++ later, action.direction = .receive)
    (otherPeers : ∀ action ∈ skipped, action.peer ≠ awaited)
    (waiting : Local.Ready candidateNext .receive awaited)
    (refused : ∀ next, ¬ Local.Step .receive awaited label sorts candidateNext next) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_of_input_mismatch_before_output value testerValid expectedValid refines candidatePeers
    testRun ownRun matched (fun action present => inputs action (List.mem_append_left _ present))
    otherPeers waiting refused

/-- Pending inputs from other peers can be deferred through a matched
prefix until the tester awaits an output. If the candidate is waiting
for an input, that state is a deadlock. -/
theorem exists_error_replacement_of_input_output_barrier [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole active awaited : Fin n}
    {tester testerNext expected candidate candidateNext next : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive ∧ action.peer ≠ awaited)
    (output : Local.Step .send active label sorts testerNext next)
    (input : Local.Ready candidateNext .receive awaited) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, after, ran, actual, peers, queues⟩ :=
    Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected testRun ownRun matched
      (fun action member => (deferred action member).1)
  have different : hole ≠ active :=
    (Global.peersDistinct_step (peers_distinct_after_local_run testRun testerValid.2.2) output).1
  refine ⟨trace, after, ran, characteristic_deadlock_input_output actual peers different output input ?_ ?_⟩
  · intro channel outside
    simp [queues, outside]
  · intro channel atCandidate sender
    simp only [queues, atCandidate, ite_true, sender]
    exact no_pending_inputs_from (fun action member => (deferred action member).2)

/-- The first unmatched tester output blocks the relay when the
candidate awaits an input with no queued message. Already anticipated
outputs are queued on channels outside the awaited relay channels. -/
theorem exists_error_replacement_of_pending_output_deadlock [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole active awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidateValid : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (pending ++ ⟨.send, active, label, sorts⟩ :: later))
    (deferred : ∀ action ∈ pending, action.direction = .receive ∧ action.peer ≠ awaited)
    (input : Local.Ready candidateNext .receive awaited) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, state, boundary, _, ran, reachedHole, reachedPeers, output, distinct, queueShape⟩ :=
    Global.characteristic_fifo_before_pending_output testerValid.2.2 candidateValid atHole projected
      testRun ownRun matched (fun action member => (deferred action member).1) rfl
  refine ⟨trace, state, ran,
    characteristic_deadlock_with_pending_sends reachedHole reachedPeers distinct output input ?_ ?_⟩
  · intro channel receiver accessible
    simp only [queueShape channel accessible, ite_eq_right receiver]
  · intro channel receiver sender
    have outside : channel.sender ≠ hole := fun same => channel.distinct (same.trans receiver.symm)
    rw [queueShape channel (.inl outside), ite_eq_left receiver, sender]
    exact no_pending_inputs_from (fun action member => (deferred action member).2)

/-- A terminated replacement is distinguished after any matched prefix
with a pending tester action or a further tester round. -/
theorem exists_error_replacement_of_terminal_left_ended [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (finished : Local.Exposes candidateNext .end)
    (unfinished : pending ≠ [] ∨ ∃ direction peer, Local.Ready testerNext direction peer) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨_, remaining, cut, finalPeers, reached, atCut, queueRun, pendingOrder, lastPeers, peerRuns⟩ :=
    Global.characteristic_fifo_matched_cut testerValid.2.2 atHole projected testRun ownRun matched
  have stopped : Local.Exposes (cut.endpoints hole) .end := atCut.symm ▸ finished
  classical
  by_cases needed : ∃ event ∈ remaining, (event : Fifo).subject = hole
  · obtain ⟨trace, after, tries, fails⟩ := terminated_endpoint_error_of_peer_continuation stopped queueRun peerRuns needed
    exact ⟨_, after, reached.append tries, fails⟩
  · have noActions : Scoped.Async.endpointTrace hole remaining = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro action present
      obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp present
      by_cases owner : event.subject = hole
      · exact needed ⟨event, member, owner⟩
      · simp [owner] at selected
    have ready : ∃ direction peer, Local.Ready testerNext direction peer := by
      rcases unfinished with missing | available
      · exact (missing (pendingOrder.symm.trans noActions)).elim
      · exact available
    let after (role : Fin n) := if role = hole then cut.endpoints hole else finalPeers role
    have stillAtHole : after hole = candidateNext := by simp [after, atCut]
    have stillPeers : Global.CharacteristicPeers hole testerNext after := by
      intro role outside
      simpa only [after, ite_eq_right outside] using lastPeers role outside
    have moves : Run Scoped.Async.Configuration.step remaining cut (.initial after) := by
      apply Scoped.Async.Configuration.run_of_endpoint_runs queueRun
      intro role
      by_cases owner : role = hole
      · subst role
        simpa [Scoped.Async.Configuration.initial, after, noActions] using
          (Run.empty : Run _ [] (cut.endpoints hole) (cut.endpoints hole))
      · simpa [Scoped.Async.Configuration.initial, after, owner] using peerRuns role owner
    obtain ⟨_, final, progresses, fails⟩ := characteristic_failure_candidate_ended stillAtHole stillPeers finished
      (peers_distinct_after_local_run testRun testerValid.2.2) ready
    exact ⟨_, final, reached.append (moves.append progresses), fails⟩

/-- If a candidate can send a sequence that the finite linear tester
cannot receive on a channel, its characteristic peers distinguish the
candidate by fair liveness. The original context starts with empty queues. -/
theorem exists_nonlive_replacement_from_characteristic_bad_send [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {expected candidate : L}
    {tested : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : (Global.linearEndpoint tested).guarded ∧ (Global.linearEndpoint tested).distinctLabels ∧
      Global.peersDistinct hole (Global.linearEndpoint tested))
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected (Global.linearEndpoint tested))
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole (Global.linearEndpoint tested) endpoints →
      ∃ (trace : List Fifo) (after : Types) (channel : Cfsm.Channel n), channel.sender = hole ∧
        Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧
        ¬ Cfsm.channelMessages .send channel trace <+:
          Scoped.Async.endpointMessages .send channel.receiver (tested.map Global.LocalAction.toAsyncAction)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testerValid.2.2
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Global.characteristic_configuration encoded testerValid.1 testerValid.2.1
  let original := replaceEndpoint (.initial endpoints) hole expected
  let replaced := replaceEndpoint original hole candidate
  have atHole : replaced.endpoints hole = candidate := by simp [replaced, replaceEndpoint]
  have peers : Global.CharacteristicPeers hole (Global.linearEndpoint tested) replaced.endpoints := by
    intro role outside
    simpa [replaced, original, replaceEndpoint, outside, Scoped.Async.Configuration.initial] using projected role
  obtain ⟨trace, after, channel, sends, run, outsidePrefix⟩ := fails replaced.endpoints atHole peers
  obtain ⟨valid, live⟩ := characteristic_fifo_environment encoded testerValid.1 testerValid.2.1 testerValid.2.2
    expectedValid refines projected aligned
  have empty : defaultQueues value original = Cfsm.emptyQueues := rfl
  have originalAtHole : original.endpoints hole = expected := by simp [original, replaceEndpoint]
  have undrained (continuation : Cfsm.Execution
      (Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)))
      (begins : continuation.states 0 = after) : ¬ continuation.Drains Scoped.Async.Configuration.queues := by
    refine Global.characteristic_fifo_no_draining_of_bad_send_prefix channel
      (sends.symm ▸ peers) (sends.symm ▸ distinct) run ?_ continuation begins
    simpa only [Scoped.Async.Configuration.initial, Cfsm.emptyQueues, List.nil_append] using outsidePrefix
  obtain ⟨context, program, atContext, accepted, typed, nonlive⟩ :=
    exists_nonlive_replacement_of_no_draining_extension value (original := original) valid live
      (fun _ _ => rfl) run (fun continuation begins _ => undrained continuation begins)
  rw [empty, originalAtHole] at accepted
  rw [empty] at nonlive
  exact ⟨context, program, atContext, accepted, typed, nonlive⟩

/-- A send that cannot be matched after a finite legal prefix gives a
fair-liveness failure with the characteristic peers of a linear tester. -/
theorem exists_nonlive_replacement_of_blocked_send_for_linear_test [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {expected candidate cut next : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)} {label : Label} {sorts : List SortName}
    (testerValid : (Global.linearEndpoint tested).guarded ∧ (Global.linearEndpoint tested).distinctLabels ∧
      Global.peersDistinct hole (Global.linearEndpoint tested))
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected (Global.linearEndpoint tested))
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (candidatePeers : Global.peersDistinct hole candidate) (ownRun : Run Global.localStep performed candidate cut)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (output : Local.Step .send peer label sorts cut next)
    (blocked : ¬ ∃ skipped later, pending = skipped ++ ⟨.send, peer, label, sorts⟩ :: later ∧
      ∀ prior ∈ skipped,
        (⟨.send, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake prior) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_nonlive_replacement_from_characteristic_bad_send value testerValid expectedValid refines distinct
  intro endpoints atHole projected
  obtain ⟨trace, _, before, _, prefixRun, atCut, _, _, _, _, ownTrace⟩ :=
    Global.characteristic_fifo_matched_cut_with_trace testerValid.2.2 atHole projected
      (Global.linearEndpoint_run tested) ownRun matched
  have different := (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) output).1
  let channel : Cfsm.Channel n := ⟨hole, peer, different⟩
  let emitted : Fifo := ⟨.send, channel, (label, sorts)⟩
  obtain ⟨after, step⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := emitted)
    (atCut.symm ▸ output : Local.Step .send peer label sorts (before.endpoints hole) next)
    (fun impossible => nomatch impossible)
  refine ⟨trace ++ [emitted], after, channel, rfl, prefixRun.append (.cons step .empty), ?_⟩
  have sentPrefix : Cfsm.channelMessages .send channel trace =
      Scoped.Async.endpointMessages .send peer (performed.map Global.LocalAction.toAsyncAction) := by
    have view : Scoped.Async.endpointMessages .send peer (Scoped.Async.endpointTrace hole trace) = _ :=
      Scoped.Async.endpointMessages_endpointTrace .send channel trace
    rw [← view, ownTrace]
  have extension : Cfsm.channelMessages .send channel (trace ++ [emitted]) =
      Scoped.Async.endpointMessages .send peer (performed.map Global.LocalAction.toAsyncAction) ++ [(label, sorts)] := by
    have split : Cfsm.channelMessages .send channel (trace ++ [emitted]) =
        Cfsm.channelMessages .send channel trace ++ Cfsm.channelMessages .send channel [emitted] :=
      List.filterMap_append
    rw [split, sentPrefix]
    simp [Cfsm.channelMessages, emitted]
  rw [extension]
  exact matched.send_not_prefix_of_blocked blocked

end Mpst.Process.Async
