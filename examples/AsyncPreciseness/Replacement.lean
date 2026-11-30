import Mpst.Process.AsyncRealization
import Mpst.Process.AsyncCharacteristicFailure

namespace Mpst.Examples.AsyncPreciseness

open Mpst
open Mpst.Process (Proc Typed)
open Mpst.Process.Async

private abbrev Endpoint := Scoped.Async.Endpoint 2 String Unit
private abbrev Types := Scoped.Async.Configuration 2 String Unit
private abbrev Value (_ : Unit) := Unit

private def channel : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
private def candidate : Endpoint := .branch (.send, 1) "Unexpected" [] .end .nil
private def original : Types := Scoped.Async.Configuration.initial (fun _ => .end)
private def sent : Scoped.Async.FifoEvent 2 String Unit := ⟨.send, channel, ("Unexpected", [])⟩
private def after : Types := ⟨fun _ => .end, fun other => if other = channel then [sent.message] else []⟩

private theorem original_live : TypeLive original := by
  intro run starts _
  have constant : ∀ i, run.states i = original := by
    intro i
    induction i with
    | zero => exact starts
    | succ i ih =>
      have legal := run.follows i
      cases dispatched : run.events i with
      | none =>
        simp only [Cfsm.ExecutionStep, dispatched] at legal
        exact legal.1.trans ih
      | some action =>
        simp only [Cfsm.ExecutionStep, dispatched] at legal
        have localStep := legal.1
        rw [ih] at localStep
        cases localStep
  constructor
  · intro i channel message tail queued
    rw [constant i] at queued
    cases queued
  · intro i channel waiting
    rw [constant i] at waiting
    obtain ⟨_, _, _, step⟩ := waiting
    cases step

private theorem emits : Scoped.Async.Configuration.step sent (replaceEndpoint original 0 candidate) after := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .selectHead
  · intro role inactive
    have different : role ≠ (0 : Fin 2) := inactive
    simp [after, replaceEndpoint, original, Scoped.Async.Configuration.initial, different]
  · have h : after.queues channel = [sent.message] := by simp [after]
    exact h
  · intro other different
    have notChannel : other ≠ channel := different
    simp [replaceEndpoint, original, Scoped.Async.Configuration.initial, Cfsm.emptyQueues, after, notChannel]

-- Replacing a finished endpoint with an unsolicited send leaves an orphan.
example : ∃ (context : Process.Sync.Context 2 String Value) (program : Proc (Fin 2) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues (.end : Endpoint) ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  let programs : Process.Programs 2 String Value := fun _ => .stop
  have err : Error ⟨programs, defaultQueues (fun _ => ()) after⟩ := by
    apply Error.orphan channel
    · simp [defaultQueues, after]
    · intro may
      obtain ⟨trace, state, message, next, ran, localStep⟩ := may
      have impossible : ∀ trace (state : Proc (Fin 2) String Value 0),
          Run (fun event before after => Process.Step event.2.1 event.2.2 event.1 before after)
            (trace : List (Direction × Fin 2 × Process.Message String Value)) .stop state → state = .stop := by
        intro trace state ran
        cases ran with
        | empty => rfl
        | @cons event _ _ _ _ step _ =>
          obtain ⟨direction, peer, payload⟩ := event
          cases direction <;> cases step
      obtain rfl := impossible trace state ran
      cases localStep
  exact exists_error_replacement_of_fifo_run (original := original) (fun _ => ())
    (fun _ => ⟨rfl, rfl, trivial⟩) original_live (fun _ _ => rfl)
    (.cons emits .empty) (fun _ => .stop) err

private def recursive : Scoped.Async.Endpoint 3 String Unit :=
  .mu (.branch (.send, 1) "Go" [] (.branch (.receive, 2) "Reply" [] (.var 0) .nil) .nil)

-- The relay ring yields a live characteristic context for the recursive endpoint.
example : ∃ context : Process.Sync.Context 3 String Value,
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues recursive := by
  have peers : Scoped.Global.peersDistinct (0 : Fin 3) recursive :=
    ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩
  exact exists_characteristic_fifo_context (fun _ => ()) (by decide) (by decide) peers

private def stopsAfterGo : Scoped.Async.Endpoint 3 String Unit :=
  .branch (.send, 1) "Go" [] .end .nil

-- The candidate completes the first round and then stops. The tester's
-- next input lets the third participant leave an orphan Reply.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues recursive ∧
      Typed program stopsAfterGo ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  have peers : Scoped.Global.peersDistinct (0 : Fin 3) recursive :=
    ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩
  have valid : recursive.guarded ∧ recursive.distinctLabels ∧ Scoped.Global.peersDistinct (0 : Fin 3) recursive :=
    ⟨by decide, by decide, peers⟩
  let following : Scoped.Async.Endpoint 3 String Unit :=
    .branch (.receive, 2) "Reply" [] recursive .nil
  have trace : Run Scoped.Global.localStep [(.send, 1, "Go", [])] recursive following :=
    .cons (Scoped.Local.Step.unfold .selectHead) .empty
  apply exists_error_replacement_of_termination_at_prefix (fun _ => ()) valid valid (.inl rfl)
    (show Scoped.Global.peersDistinct (0 : Fin 3) stopsAfterGo from ⟨by decide, trivial, trivial⟩)
    trace (.cons (Scoped.Local.Step.selectHead (next := .end)) .empty)
  exact .inl ⟨.end, .receive, 2, "Reply", [], recursive, .selectHead⟩

private def awaitsMore : Endpoint := .branch (.receive, 1) "More" [] .end .nil
private def expectsPongFirst : Endpoint :=
  .branch (.receive, 1) "Pong" [] (.branch (.send, 1) "Ping" [] awaitsMore .nil) .nil
private def sendsPingFirst : Endpoint :=
  .branch (.send, 1) "Ping" [] (.branch (.receive, 1) "Pong" [] .end .nil) .nil

-- Ping legally overtakes Pong on the reverse channel. The candidate then
-- stops, leaving the additional input More unconsumed.
example : ∃ (context : Process.Sync.Context 2 String Value) (program : Proc (Fin 2) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues expectsPongFirst ∧
      Typed program sendsPingFirst ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  have valid : expectsPongFirst.guarded ∧ expectsPongFirst.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 2) expectsPongFirst :=
    ⟨by decide, by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩⟩
  have candidatePeers : Scoped.Global.peersDistinct (0 : Fin 2) sendsPingFirst :=
    ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩
  have expectedRun : Run Scoped.Global.localStep [(.receive, 1, "Pong", []), (.send, 1, "Ping", [])]
      expectsPongFirst awaitsMore := .cons .selectHead (.cons .selectHead .empty)
  have candidateRun : Run Scoped.Global.localStep [(.send, 1, "Ping", []), (.receive, 1, "Pong", [])]
      sendsPingFirst .end := .cons .selectHead (.cons .selectHead .empty)
  refine exists_error_replacement_of_termination_after_anticipated_send
    (skipped := [(.receive, 1, "Pong", [])]) (fun _ => ()) valid valid (.inl rfl) candidatePeers
    ?_ expectedRun candidateRun ?_
  · intro action member
    obtain rfl := List.mem_singleton.mp member
    exact .inl rfl
  · exact .inl ⟨.end, .receive, 1, "More", [], .end, .selectHead⟩

private def expectsPayload : Endpoint := .branch (.send, 1) "Unexpected" [()] .end .nil

-- The label matches, but the receiver rejects the empty payload signature.
example : ∃ (context : Process.Sync.Context 2 String Value) (program : Proc (Fin 2) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues expectsPayload ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  have valid : expectsPayload.guarded ∧ expectsPayload.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 2) expectsPayload :=
    ⟨by decide, by decide, ⟨by decide, trivial, trivial⟩⟩
  have observed : Scoped.Local.observes expectsPayload (.choice .send 1 ⟨"Unexpected", [()], .end⟩ []) :=
    ⟨_, .branch, rfl⟩
  apply exists_error_replacement_after_characteristic_prefix (fun _ => ()) valid valid (.inl rfl)
    .empty (show Run Scoped.Global.localStep [] candidate candidate from .empty)
  intro endpoints atHole projected
  exact characteristic_failure_output_signature (by decide) atHole projected observed
    (show Scoped.Local.Step .send 1 "Unexpected" [] candidate .end from .selectHead)
    (by decide)

private abbrev ThreePartyEndpoint := Scoped.Async.Endpoint 3 String Unit

private def input (peer : Fin 3) (label : String) (next : ThreePartyEndpoint) : ThreePartyEndpoint :=
  .branch (.receive, peer) label [] next .nil

private def missingInput : ThreePartyEndpoint := input 1 "More" .end
private def expectsABFirst : ThreePartyEndpoint := input 1 "A" (input 1 "B" (input 2 "Later" missingInput))
private def receivesLaterFirst : ThreePartyEndpoint := input 2 "Later" (input 1 "A" (input 1 "B" .end))

-- A and B queue on the same channel while the peers advance to Later.
-- The replacement consumes Later, A, and B, then stops before More.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues expectsABFirst ∧
      Typed program receivesLaterFirst ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  have valid : expectsABFirst.guarded ∧ expectsABFirst.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) expectsABFirst :=
    ⟨by decide, by decide,
      ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  have candidatePeers : Scoped.Global.peersDistinct (0 : Fin 3) receivesLaterFirst :=
    ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩
  have testRun :
      Run Scoped.Global.localStep [(.receive, 1, "A", []), (.receive, 1, "B", []), (.receive, 2, "Later", [])]
        expectsABFirst missingInput := .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  have candidateRun :
      Run Scoped.Global.localStep [(.receive, 2, "Later", []), (.receive, 1, "A", []), (.receive, 1, "B", [])]
        receivesLaterFirst .end := .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  refine exists_error_replacement_of_termination_after_anticipation
    (skipped := [(.receive, 1, "A", []), (.receive, 1, "B", [])])
    (fun _ => ()) valid valid (.inl rfl) candidatePeers ?_ testRun candidateRun ?_
  · intro action belongs
    rcases List.mem_cons.mp belongs with rfl | later
    · exact ⟨rfl, by decide⟩
    · obtain rfl := List.mem_singleton.mp later
      exact ⟨rfl, by decide⟩
  · exact .inl ⟨.end, .receive, 1, "More", [], .end, .selectHead⟩

private def asksThenSends : ThreePartyEndpoint :=
  input 1 "A" (input 2 "B" (.branch (.send, 1) "C" [] missingInput .nil))
private def sendsThenSwapsInputs : ThreePartyEndpoint :=
  .branch (.send, 1) "C" [] (input 2 "B" (input 1 "A" .end)) .nil

-- C crosses both inputs, then B crosses A. The whole matched block
-- returns to empty queues before the additional input exposes the failure.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues asksThenSends ∧
      Typed program sendsThenSwapsInputs ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  let a : Scoped.Global.LocalAction (Fin 3) String Unit := (.receive, 1, "A", [])
  let b : Scoped.Global.LocalAction (Fin 3) String Unit := (.receive, 2, "B", [])
  let c : Scoped.Global.LocalAction (Fin 3) String Unit := (.send, 1, "C", [])
  have valid : asksThenSends.guarded ∧ asksThenSends.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) asksThenSends :=
    ⟨by decide, by decide,
      ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  have candidatePeers : Scoped.Global.peersDistinct (0 : Fin 3) sendsThenSwapsInputs :=
    ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩
  have testRun : Run Scoped.Global.localStep [a, b, c] asksThenSends missingInput :=
    .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  have candidateRun : Run Scoped.Global.localStep [c, b, a] sendsThenSwapsInputs .end :=
    .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  refine exists_error_replacement_of_termination_after_finite_refinement
    (fun _ => ()) valid valid (.inl rfl) candidatePeers testRun candidateRun ?_ ?_
  · open Scoped.Local.Async in
    apply Refines.of_step
    refine .matchAction c.toAsyncAction [a.toAsyncAction, b.toAsyncAction] _ .end ?_ ?_ ?_
    · intro crossed member
      rcases List.mem_cons.mp member with rfl | last
      · exact .inl rfl
      · obtain rfl := List.mem_singleton.mp last
        exact .inl rfl
    · intro _ direction peer
      change (Path.cons b.toAsyncAction (Path.cons a.toAsyncAction Path.end)).Occurs _ ↔
        (Path.cons a.toAsyncAction (Path.cons b.toAsyncAction Path.end)).Occurs _
      simp only [Path.occurs_cons, or_left_comm]
    · apply Refines.of_step
      refine .matchAction b.toAsyncAction [a.toAsyncAction] _ .end ?_ (fun _ _ _ => Iff.rfl) (Refines.refl _)
      intro crossed member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rfl, by decide⟩
  · exact .inl ⟨.end, .receive, 1, "More", [], .end, .selectHead⟩

private def receivesOnlyLater : ThreePartyEndpoint := input 2 "Later" .end

-- The selected input has arrived, so the earlier A is already buffered.
-- The replacement stops at this cut and leaves A orphaned.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues expectsABFirst ∧
      Typed program receivesOnlyLater ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  let a : Scoped.Local.Async.Action (Fin 3) String Unit := ⟨.receive, 1, "A", []⟩
  let b : Scoped.Local.Async.Action (Fin 3) String Unit := ⟨.receive, 1, "B", []⟩
  let selected : Scoped.Local.Async.Action (Fin 3) String Unit := ⟨.receive, 2, "Later", []⟩
  have valid : expectsABFirst.guarded ∧ expectsABFirst.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) expectsABFirst :=
    ⟨by decide, by decide,
      ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  have testRun :
      Run Scoped.Global.localStep [(.receive, 1, "A", []), (.receive, 1, "B", []), (.receive, 2, "Later", [])]
        expectsABFirst missingInput := .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  refine exists_error_replacement_of_overtaken_input
    (performed := []) (prior := a) (selected := selected) (skipped := [b]) (later := [])
    (fun _ => ()) valid valid (.inl rfl) testRun
    (show Run Scoped.Global.localStep [_] receivesOnlyLater .end from .cons .selectHead .empty)
    (.empty _) rfl ?_ (.inl .end)
  intro input member
  rcases List.mem_cons.mp member with rfl | later
  · exact ⟨rfl, by decide⟩
  · obtain rfl := List.mem_singleton.mp later
    exact ⟨rfl, by decide⟩

private def request : ThreePartyEndpoint :=
  .branch (.send, 1) "Request" [] (input 1 "Ack" .end) .nil
private def waitsForTrigger : ThreePartyEndpoint := input 2 "Trigger" request
private def waitsForAck : ThreePartyEndpoint :=
  input 1 "Ack" (input 2 "Trigger" (.branch (.send, 1) "Request" [] .end .nil))

-- Trigger is queued from role 2. The replacement awaits Ack from role 1,
-- which is waiting for Request. Trigger remains usable by a later local input.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues waitsForTrigger ∧
      Typed program waitsForAck ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  let trigger : Scoped.Global.LocalAction (Fin 3) String Unit := (.receive, 2, "Trigger", [])
  have valid : waitsForTrigger.guarded ∧ waitsForTrigger.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) waitsForTrigger :=
    ⟨by decide, by decide,
      ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩⟩
  have tested : Run Scoped.Global.localStep [trigger] waitsForTrigger request :=
    .cons .selectHead .empty
  refine exists_error_replacement_of_input_output_barrier
    (fun _ => ()) valid valid (.inl rfl) tested
    (show Run Scoped.Global.localStep [] waitsForAck waitsForAck from .empty)
    (.empty _) ?_
    (show Scoped.Local.Step .send 1 "Request" [] request (input 1 "Ack" .end) from .selectHead)
    (show Scoped.Local.Ready waitsForAck .receive 1 from ⟨"Ack", [], _, .selectHead⟩)
  intro action member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨rfl, by decide⟩

private def heartbeats : ThreePartyEndpoint :=
  .mu (.branch (.receive, 2) "Heartbeat" [] (.var 0) .nil)

private def heartbeatAction : Scoped.Local.Async.Action (Fin 3) String Unit :=
  ⟨.receive, 2, "Heartbeat", []⟩

private def heartbeatPath :
    Scoped.Local.Async.Path (Scoped.Local.Async.Action (Fin 3) String Unit) :=
  ⟨fun _ => some heartbeatAction, fun _ stopped => by cases stopped⟩

private theorem heartbeats_unique (path : Scoped.Local.Async.Path _) :
    Scoped.Local.Async.Follows Scoped.Local.observes heartbeats path → path = heartbeatPath := by
  open Scoped.Local Scoped.Local.Async in
  intro follows
  have exposes : observes heartbeats (.choice .receive 2 ⟨"Heartbeat", [], heartbeats⟩ []) :=
    ⟨_, .unfold .branch, rfl⟩
  have fixed (index : Nat) (other : Path _) (walks : Follows observes heartbeats other) :
      other.atIndex index = some heartbeatAction := by
    induction index generalizing other with
    | zero | succ index ih =>
      rcases (Follows.eq_1 _ _ _).mp walks with ⟨_, done⟩ | ⟨action, state, head, ⟨_, seen, move⟩, rest⟩
      · cases observes_functional done exposes
      · rw [observes_functional seen exposes] at move
        obtain ⟨dir, peer, label, sorts⟩ := action
        change Head.Step dir peer label sorts (.choice .receive 2 ⟨"Heartbeat", [], heartbeats⟩ []) state at move
        cases move with
        | choose member =>
          obtain ⟨rfl, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj (List.mem_singleton.mp member)
          first
          | exact head
          | exact ih _ rest
  exact Path.ext (funext (fun index => fixed index path follows))

-- The tester can keep receiving Heartbeat from role 2 forever. The
-- replacement awaits Ack from role 1, which never sends to the hole.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues heartbeats ∧
      Typed program waitsForAck ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  have valid : heartbeats.guarded ∧ heartbeats.distinctLabels ∧ Scoped.Global.peersDistinct (0 : Fin 3) heartbeats :=
    ⟨by decide, by decide, ⟨by decide, trivial, trivial⟩⟩
  have candidatePeers : Scoped.Global.peersDistinct (0 : Fin 3) waitsForAck :=
    ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩
  exact exists_error_replacement_of_absent_input_path
    (path := heartbeatPath) (fun _ => ()) valid valid (.inl rfl) candidatePeers
    .empty .empty (.empty []) (by decide) (by decide) heartbeats_unique
    (fun _ => ⟨heartbeatAction, rfl, rfl, by decide⟩)
    (show Scoped.Local.Step .receive 1 "Ack" [] waitsForAck _ from .selectHead)

private def triggerThenRequest : ThreePartyEndpoint :=
  input 2 "Trigger"
    (.branch (.send, 1) "Request" [] (.branch (.send, 2) "Early" [] (input 1 "Ack" .end) .nil) .nil)

private def sendsEarlyThenWaits : ThreePartyEndpoint :=
  .branch (.send, 2) "Early" [] waitsForAck .nil

-- Early crosses the pending Request because it is sent to a different peer.
-- The queued Early and Trigger are on channels the waiting roles cannot read.
example : ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ Accepts context Cfsm.emptyQueues triggerThenRequest ∧
      Typed program sendsEarlyThenWaits ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  let trigger : Scoped.Global.LocalAction (Fin 3) String Unit := (.receive, 2, "Trigger", [])
  let request : Scoped.Global.LocalAction (Fin 3) String Unit := (.send, 1, "Request", [])
  let early : Scoped.Global.LocalAction (Fin 3) String Unit := (.send, 2, "Early", [])
  have valid : triggerThenRequest.guarded ∧ triggerThenRequest.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) triggerThenRequest :=
    ⟨by decide, by decide,
      ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩
  have candidateValid : Scoped.Global.peersDistinct (0 : Fin 3) sendsEarlyThenWaits :=
    ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩
  have tested : Run Scoped.Global.localStep [trigger, request, early] triggerThenRequest (input 1 "Ack" .end) :=
    .cons .selectHead (.cons .selectHead (.cons .selectHead .empty))
  have actual : Run Scoped.Global.localStep [early] sendsEarlyThenWaits waitsForAck := .cons .selectHead .empty
  refine exists_error_replacement_of_pending_output_deadlock (pending := [trigger.toAsyncAction]) (later := [])
    (active := 1) (label := "Request") (sorts := []) (fun _ => ()) valid valid (.inl rfl) candidateValid
    tested actual ?_ ?_ (show Scoped.Local.Ready waitsForAck .receive 1 from ⟨"Ack", [], _, .selectHead⟩)
  · refine .advance early.toAsyncAction [trigger.toAsyncAction, request.toAsyncAction] [] ?_ (.empty _)
    intro action member
    rcases List.mem_cons.mp member with rfl | last
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp last
      exact .inr (by decide)
  · intro action member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, by decide⟩

private def skipsForever : ThreePartyEndpoint :=
  .mu (.branch (.send, 1) "Skip" [] (.var 0) .nil)

private def usesOrSkips : ThreePartyEndpoint :=
  .mu (.branch (.send, 1) "Use" [] (.branch (.receive, 1) "Old" [] (.var 0) .nil)
    (.cons "Skip" [] (.var 0) .nil))

private def expectsOldThenNew : ThreePartyEndpoint := input 1 "Old" (input 2 "New" skipsForever)
private def receivesNewThenChooses : ThreePartyEndpoint := input 2 "New" usesOrSkips

private def skipHeads (_ : Unit) : Scoped.Local.Head (Fin 3) String Unit Unit :=
  .choice .send 1 ⟨"Skip", [], ()⟩ []

private def skipTree : Scoped.Local.Async.Tree (Fin 3) String Unit :=
  Scoped.Local.Async.Tree.ofHeads skipHeads ()

private theorem skipPruning : Scoped.Local.Async.Prunes .send Scoped.Local.observes usesOrSkips skipTree := by
  open Scoped.Local.Async in
  apply Prunes.of_coalgebra .send skipHeads (fun source _ => source = usesOrSkips) ?_ (b := ()) rfl
  rintro _ _ rfl
  refine ⟨.choice .send 1 ⟨"Use", [], input 1 "Old" usesOrSkips⟩ [⟨"Skip", [], usesOrSkips⟩],
    ⟨_, .unfold .branch, rfl⟩, .select ?_⟩
  intro alternative offered
  obtain rfl := List.mem_singleton.mp offered
  exact ⟨⟨"Skip", [], usesOrSkips⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl⟩

private theorem skipOmitsReceive :
    skipTree.Avoids (fun direction peer => (direction, peer) = (.receive, 1)) := by
  open Scoped.Local.Async in
  apply Tree.Avoids.coinduct _ (· = skipTree) ?_ _ rfl
  rintro _ rfl
  change Head.avoids (Tree.ofHeads skipHeads ()).head _ ∧ _
  rw [Tree.head_ofHeads]
  refine ⟨by simp [skipHeads, Head.avoids, Scoped.Local.Head.map], ?_⟩
  intro alt present
  have only : alt = ⟨"Skip", [], skipTree⟩ := List.mem_singleton.mp present
  rw [only]

-- The full type can still read Old via Use. The implementation that
-- always chooses Skip leaves the overtaken Old message orphaned.
example : TypeMayAct usesOrSkips .receive 1 ∧
    ∃ (context : Process.Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
      context.hole = 0 ∧ Accepts context Cfsm.emptyQueues expectsOldThenNew ∧
        Typed program receivesNewThenChooses ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  constructor
  · exact ⟨[(.send, 1, "Use", [])], input 1 "Old" usesOrSkips,
      .cons (.unfold .selectHead) .empty, "Old", [], usesOrSkips, .selectHead⟩
  let old : Scoped.Local.Async.Action (Fin 3) String Unit := ⟨.receive, 1, "Old", []⟩
  let newer : Scoped.Local.Async.Action (Fin 3) String Unit := ⟨.receive, 2, "New", []⟩
  have valid : expectsOldThenNew.guarded ∧ expectsOldThenNew.distinctLabels ∧
      Scoped.Global.peersDistinct (0 : Fin 3) expectsOldThenNew :=
    ⟨by decide, by decide, ⟨by decide, ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩, trivial⟩⟩
  have tested : Run Scoped.Global.localStep [(.receive, 1, "Old", []), (.receive, 2, "New", [])]
      expectsOldThenNew skipsForever :=
    .cons .selectHead (.cons .selectHead .empty)
  have actual : Run Scoped.Global.localStep [(.receive, 2, "New", [])] receivesNewThenChooses usesOrSkips :=
    .cons .selectHead .empty
  refine exists_error_replacement_of_lost_input_in_pruning
    (prior := old) (selected := newer) (performed := []) (skipped := []) (later := [])
    (fun _ => ()) valid valid (.inl rfl) tested actual (.empty _) rfl ?_
    skipPruning skipOmitsReceive
  intro action preceding
  obtain rfl := List.mem_singleton.mp preceding
  exact ⟨rfl, by decide⟩

end Mpst.Examples.AsyncPreciseness
