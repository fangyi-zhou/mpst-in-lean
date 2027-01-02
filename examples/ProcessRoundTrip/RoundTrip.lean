import Mpst.Process.Core.Conformance

namespace Mpst.Examples.ProcessRoundTrip

open Mpst
open Mpst.Process

private abbrev Value (_ : Unit) := Nat
private abbrev Program := Proc (Fin 2) String Value
private abbrev LocalType := Scoped.Local (Fin 2) String Unit
private abbrev Session := Configuration 2 String Value

private def requestChannel : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
private def responseChannel : Cfsm.Channel 2 := ⟨1, 0, by decide⟩

private def message (label : String) (value : Nat) : Message String Value :=
  ⟨label, [()], (value, ())⟩

private def global : Scoped.Global (Fin 2) String Unit 0 :=
  .mu (.branch ⟨0, 1, by decide⟩ "request" [()]
    (.branch ⟨1, 0, by decide⟩ "reply" [()] (.var 0) (.cons "reject" [()] (.var 0) .nil))
    .nil)

private def clientType : LocalType 0 :=
  .mu (.branch (.send, 1) "request" [()]
    (.branch (.receive, 1) "reply" [()] (.var 0) (.cons "reject" [()] (.var 0) .nil))
    .nil)

private def serverType : LocalType 0 :=
  .mu (.branch (.receive, 0) "request" [()]
    (.branch (.send, 0) "reply" [()] (.var 0) (.cons "reject" [()] (.var 0) .nil))
    .nil)

private def clientBody (value : Nat) : Program 1 :=
  .send 1 (message "request" value) (.recv 1
    (.cons "reply" [()] (fun _ => .var 0)
      (.cons "reject" [()] (fun _ => .var 0) .nil)))

private def serverBody : Program 1 :=
  .recv 0 (.cons "request" [()] (fun payload =>
    .cond (payload.1 % 2 == 0)
      (.send 0 (message "reply" (payload.1 + 1)) (.var 0))
      (.send 0 (message "reject" payload.1) (.var 0))) .nil)

private def client (value : Nat) : Endpoint Value clientType :=
  ⟨.mu (clientBody value), .mu (.send .here (.recv (.cons (fun _ => .var) (.cons (fun _ => .var) .nil))))⟩

private def server : Endpoint Value serverType :=
  ⟨.mu serverBody, .mu (.recv (.cons
    (fun _ => .cond (.send .here .var) (.send (.there .here) .var)) .nil))⟩

private def pair {A : Type} (first second : A) (role : Fin 2) : A :=
  if role = 0 then first else second

private theorem twoRoles (role : Fin 2) : role = 0 ∨ role = 1 := by
  have bound := role.isLt
  have values : role.val = 0 ∨ role.val = 1 := by omega
  exact values.imp Fin.ext Fin.ext

private theorem idle_server {before after serverProgram : Program 0} {role : Fin 2} (idle : role ≠ 0) :
    pair after serverProgram role = pair before serverProgram role := by
  simp [pair, idle]

private theorem idle_client {clientProgram before after : Program 0} {role : Fin 2} (idle : role ≠ 1) :
    pair clientProgram after role = pair clientProgram before role := by
  rcases twoRoles role with rfl | rfl
  · rfl
  · exact (idle rfl).elim

private theorem projected (role : Fin 2) :
    Scoped.Global.project role global = some (pair clientType serverType role) := by
  rcases twoRoles role with rfl | rfl <;> rfl

private def start (value : Nat) : Session :=
  Configuration.initial (pair (client value).val server.val)

private theorem typed (value : Nat) (role : Fin 2) :
    Typed ((start value).programs role) (pair clientType serverType role) := by
  rcases twoRoles role with rfl | rfl
  · exact (client value).property
  · exact server.property

private def request (direction : Direction) (value : Nat) : Event 2 String Value :=
  ⟨direction, requestChannel, message "request" value⟩

private def response (direction : Direction) (label : String) (value : Nat) : Event 2 String Value :=
  ⟨direction, responseChannel, message label value⟩

private def clientWaiting (value : Nat) : Program 0 :=
  .recv 1 (.cons "reply" [()] (fun _ => (client value).val)
    (.cons "reject" [()] (fun _ => (client value).val) .nil))

private def serverResponding (value : Nat) : Program 0 :=
  .cond (value % 2 == 0)
    (.send 0 (message "reply" (value + 1)) server.val)
    (.send 0 (message "reject" value) server.val)

private def singleQueue (channel : Cfsm.Channel 2) (item : Message String Value) :
    Cfsm.Queues 2 (Message String Value) :=
  fun other => if other = channel then [item] else []

private theorem send_enqueue (event : Event 2 String Value) (sending : event.direction = .send) :
    Cfsm.QueueStep event Cfsm.emptyQueues (singleQueue event.channel event.message) := by
  refine ⟨?_, ?_⟩
  · simp [sending, singleQueue, Cfsm.emptyQueues]
  · intro other different
    simp [singleQueue, Cfsm.emptyQueues, different]

private theorem recv_dequeue (event : Event 2 String Value) (receiving : event.direction = .receive) :
    Cfsm.QueueStep event (singleQueue event.channel event.message) Cfsm.emptyQueues := by
  refine ⟨?_, ?_⟩
  · simp [receiving, singleQueue, Cfsm.emptyQueues]
  · intro other different
    simp [singleQueue, Cfsm.emptyQueues, different]

private def requested (value : Nat) : Session :=
  ⟨pair (clientWaiting value) server.val, singleQueue requestChannel (message "request" value)⟩

private def received (value : Nat) : Session :=
  ⟨pair (clientWaiting value) (serverResponding value), Cfsm.emptyQueues⟩

private def responded (value : Nat) (label : String) (result : Nat) : Session :=
  ⟨pair (clientWaiting value) server.val, singleQueue responseChannel (message label result)⟩

private theorem client_sends (value : Nat) :
    Configuration.step (request .send value) (start value) (requested value) :=
  ⟨.unfold .send, fun _ idle => idle_server idle, send_enqueue _ rfl⟩

private theorem server_receives (value : Nat) :
    Configuration.step (request .receive value) (requested value) (received value) := by
  refine ⟨.unfold (.recv ?_), (fun _ idle => idle_client idle), recv_dequeue _ rfl⟩
  · simp only [Inputs.substitute]
    exact .here (Value := Value) (sorts := [()])
      (continuation := fun payload => serverResponding payload.1) (payload := (value, ()))

private theorem server_replies :
    Configuration.step (response .send "reply" 5) (received 4) (responded 4 "reply" 5) :=
  ⟨.condTrue .send, fun _ idle => idle_client idle, send_enqueue _ rfl⟩

private theorem server_rejects :
    Configuration.step (response .send "reject" 3) (received 3) (responded 3 "reject" 3) :=
  ⟨.condFalse .send, fun _ idle => idle_client idle, send_enqueue _ rfl⟩

private theorem client_gets_reply :
    Configuration.step (response .receive "reply" 5) (responded 4 "reply" 5) (start 4) := by
  refine ⟨.recv ?_, (fun _ idle => idle_server idle), recv_dequeue _ rfl⟩
  · exact .here (Value := Value) (sorts := [()])
      (continuation := fun _ => (client 4).val) (payload := (5, ()))

private theorem client_gets_rejection :
    Configuration.step (response .receive "reject" 3) (responded 3 "reject" 3) (start 3) := by
  refine ⟨.recv (.there ?_), (fun _ idle => idle_server idle), recv_dequeue _ rfl⟩
  · exact .here (Value := Value) (sorts := [()])
      (continuation := fun _ => (client 3).val) (payload := (3, ()))

private def round (input : Nat) (label : String) (output : Nat) : List (Event 2 String Value) :=
  [request .send input, request .receive input, response .send label output, response .receive label output]

private theorem reply_round : Run Configuration.step (round 4 "reply" 5) (start 4) (start 4) :=
  .cons (client_sends 4) (.cons (server_receives 4) (.cons server_replies (.cons client_gets_reply .empty)))

private theorem reject_round : Run Configuration.step (round 3 "reject" 3) (start 3) (start 3) :=
  .cons (client_sends 3) (.cons (server_receives 3) (.cons server_rejects (.cons client_gets_rejection .empty)))

example : Scoped.Async.Traces global ((round 4 "reply" 5 ++ round 4 "reply" 5).map Event.toGlobal) :=
  plain_global_traces_of_run projected (typed 4) (reply_round.append reply_round)

example : Scoped.Async.Traces global ((round 3 "reject" 3).map Event.toGlobal) :=
  plain_global_traces_of_run projected (typed 3) reject_round

private theorem compilation_succeeds (role : Fin 2) :
    ∃ machine, Cfsm.compileLocal role (pair clientType serverType role) = .ok machine := by
  rcases twoRoles role with rfl | rfl <;> exact ⟨_, rfl⟩

/-- Compiling the projected types also admits the value-erased reply trace. -/
example : ∃ system : Cfsm.Network 2 (String × List Unit),
    (∀ role, Cfsm.compileLocal role (pair clientType serverType role) = .ok (system role)) ∧
    ∃ after, Run Cfsm.Step ((round 4 "reply" 5).map Event.erase) (Cfsm.initial system) after := by
  let system : Cfsm.Network 2 (String × List Unit) :=
    fun role => Classical.choose (compilation_succeeds role)
  have compiled (role : Fin 2) :
      Cfsm.compileLocal role (pair clientType serverType role) = .ok (system role) :=
    Classical.choose_spec (compilation_succeeds role)
  refine ⟨system, compiled, ?_⟩
  have run := (Scoped.Async.compiled_traces_iff projected compiled _).mp
    (plain_global_traces_of_run projected (typed 4) reply_round)
  simpa [List.map_map, Function.comp_def, Event.toGlobal] using run

/-- Even with the same label and sorts, a later value cannot skip the queue head. -/
example (after : Session) :
    ¬ Configuration.step (request .receive 3)
      { requested 4 with queues := fun channel =>
          if channel = requestChannel then [message "request" 4, message "request" 3] else [] }
      after := by
  intro step
  have head : message "request" 4 = message "request" 3 :=
    (List.cons.inj (show _ = message "request" 3 :: after.queues requestChannel from step.2.2.1)).1
  cases head

end Mpst.Examples.ProcessRoundTrip
