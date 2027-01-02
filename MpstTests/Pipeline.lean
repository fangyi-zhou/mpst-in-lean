import MpstTests.Support

open Mpst.Scribble

namespace MpstTests

def checkScribblePipeline : IO Unit := do
  let source := "
    protocol Loop(role Z, role A, role Idle) {
      rec Again {
        request(Int) from Z to A;
        reply() from A to Z;
        continue Again;
      }
    }
    protocol Empty(role B) {}"
  let .ok [loop, empty] := projectSource source .plain
    | throw (IO.userError "pipeline lost a protocol or failed to project")
  check (loop.name == "Loop" && empty.name == "Empty" &&
    loop.endpoints.map Prod.fst == ["Z", "A", "Idle"]) "pipeline changed declaration order"
  let some .end := loop.endpoint? "Idle"
    | throw (IO.userError "unused role did not project to end")
  check (loop.endpoint? "Missing").isNone "pipeline returned an endpoint for an unknown role"

  let some z := loop.roles.finIdxOf? "Z" | throw (IO.userError "missing role Z")
  let .mu (.branch (.send, peer) "request" ["Int"] _ .nil) := loop.locals[z]
    | throw (IO.userError "indexed endpoint lost the request")
  check (z.val == 0 && peer.val == 1) "indices must follow declaration order"
  let some named := loop.endpoint? "Z" | throw (IO.userError "missing named endpoint")
  check (named.mapRole loop.roles.finIdxOf? == some loop.locals[z]) "named view changed the endpoint"
  let .error (.lower bad) := projectSource "
    protocol Bad(role Sender, role Receiver) {
      choice at Sender { wrong() from Receiver to Sender; }
    }" | throw (IO.userError "indexed lowering lost the chooser check")
  check (bad.message.contains "'Sender'") "indexed diagnostics must retain the chooser name"
  let .error (.lower _) := compileSource "protocol Bad(role A, role A) {}"
    | throw (IO.userError "duplicate role table accepted")
  let .error (.lower _) := compileSource "protocol Bad(role A) { x() from A to B; }"
    | throw (IO.userError "undeclared role accepted")
  let .ok compiled := loop.compile
    | throw (IO.userError "pipeline failed to compile the projected loop")
  check (compiled.machines.map (·.role) == ["Z", "A", "Idle"]) "compiler changed the role numbering"
  let (some requester, some responder, some idle) :=
    (compiled.machine? "Z", compiled.machine? "A", compiled.machine? "Idle")
    | throw (IO.userError "a declared role has no compiled machine")
  let some request := requester.transitions.find? (·.direction == .send)
    | throw (IO.userError "requester's send transition is missing")
  let some response := requester.transitions.find? (·.direction == .receive)
    | throw (IO.userError "requester's receive transition is missing")
  check (requester.transitions.length == 2 &&
      request == ⟨requester.machine.start.val, response.source, .send, "A", "request", ["Int"]⟩ &&
      response == ⟨request.target, requester.machine.start.val, .receive, "A", "reply", []⟩)
    "named transitions changed the peer, payload, or back edge"
  check (responder.transitions.map (·.peer) == ["Z", "Z"]) "responder's peer name was lost"
  check (idle.machine.size == 1 && idle.transitions.isEmpty) "unused role should have no transitions"

def checkCalls : IO Unit := do
  let source := include_str "../examples/Calls.scr"
  let doc ← checked (Mpst.Scribble.parse source)
  let [session, ping] ← checked (lower doc)
    | throw (IO.userError "auxiliary declarations escaped as entry points")
  let .mu (.mu (.branch ⟨"Client", "Server", _⟩ "retry" ["Int"] (.var inner)
      (.cons "submit" [] (.branch ⟨"Server", "Client", _⟩ "reply" ["String"]
        (.branch _ "more" [] (.var outer) (.cons "quit" [] .end .nil)) .nil) .nil))) := session.type
    | throw (IO.userError "helper exit lost the caller's suffix or changed role substitution")
  check (inner.val == 0 && outer.val == 1) "helper captured the caller's binder"
  let .mu (.branch ⟨"A", "B", _⟩ "ping" [] (.branch ⟨"B", "A", _⟩ "ping" []
      (.var back) .nil) .nil) := ping.type
    | throw (IO.userError "role permutation closed the cycle too early")
  check (back.val == 0) "permuted call lost its back edge"
  for mode in [ProjectionMode.plain, .full] do
    let .ok [first, second] := compileSource source mode
      | throw (IO.userError s!"failed to compile returning and permuted helpers with {mode}")
    check (first.name == "Session" && second.name == "PingPong") "entry order changed"
  let .ok [caller, callee] := compileSource "
    protocol Entry(role A, role B) {
      choice at A { do Leaf(B, A); } or { no() from A to B; }
      do Leaf(A, B);
    }
    protocol Leaf(role X, role Y) { yes() from Y to X; }"
    | throw (IO.userError "public call in a choice or repeated call failed")
  check (caller.name == "Entry" && callee.name == "Leaf") "public callee was hidden"
  let mutualCalls ← lowerOne "
    protocol Main(role A, role B) { do Left(A, B); done() from B to A; }
    aux protocol Left(role X, role Y) { enter() from X to Y; do Right(Y, X); }
    aux protocol Right(role X, role Y) {
      choice at X { again() from X to Y; do Left(Y, X); } or { exit() from X to Y; }
    }"
  let .mu (.branch _ "enter" [] (.branch _ "again" [] (.var _)
      (.cons "exit" [] (.branch _ "done" [] .end .nil) .nil)) .nil) := mutualCalls
    | throw (IO.userError "mutual recursion must resume the caller only on exit")
  let bad (src message : String) : IO Unit := do
    let parsed ← checked (Mpst.Scribble.parse src)
    expectError (lower parsed) message
  let helper := " aux protocol Q(role X, role Y) { m() from X to Y; }"
  bad ("protocol P(role A, role B) { do Q(A); }" ++ helper) "expects 2 roles"
  bad ("protocol P(role A, role B) { do Q(A,A); }" ++ helper) "duplicate role argument"
  bad ("protocol P(role A, role B) { do Q(A,C); }" ++ helper) "undeclared role"
  bad "protocol P(role A) { do P(A); }" "unguarded"
  bad "protocol P(role A, role B) { m() from A to B; do P(A,B); x() from B to A; }" "non-tail"
  bad "protocol P(role A, role B) { rec L { m() from A to B; do Q(A,B); } }
    aux protocol Q(role X, role Y) { continue L; }" "unbound recursion variable"
  bad "protocol P(role A, role B) { do Q(A,B); }
    aux protocol Q(role X, role Y) { a() from A to Y; }" "undeclared role"

def checkNumericLabels : IO Unit := do
  let .ok [compiled] := compileSource "
    protocol 2Party(role 0, role B) {
      001(Int) from 0 to B;
      2nd() from B to 0;
    }"
    | throw (IO.userError "numeric and digit-initial names failed to compile")
  let some machine := compiled.machine? "0"
    | throw (IO.userError "numeric role missing")
  check (machine.transitions.any (fun edge => edge.direction == .send && edge.label == "1") &&
    machine.transitions.any (fun edge => edge.direction == .receive && edge.label == "2nd"))
    "numeric labels should normalize decimal digits and preserve mixed names"
  expectLowerError "choice at A { 1() from A to B; } or { 01() from A to B; }"
    "duplicate choice label"

end MpstTests
