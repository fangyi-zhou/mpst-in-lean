import MpstTests.Support
import Mpst.Scribble.Syntax.Grammar

open Mpst.Scribble

namespace MpstTests

example :
    Grammar.Block
      [⟨.symbol "{", ⟨1, 1⟩⟩, ⟨.word "rec", ⟨1, 3⟩⟩, ⟨.word "X", ⟨1, 7⟩⟩,
        ⟨.symbol "{", ⟨1, 9⟩⟩, ⟨.symbol "}", ⟨1, 10⟩⟩, ⟨.symbol "}", ⟨1, 12⟩⟩]
      [.recursion ⟨"X", ⟨1, 7⟩⟩ []] :=
  .braced (.cons (.recursion
    (show Grammar.simpleName [⟨.word "X", ⟨1, 7⟩⟩] ⟨"X", ⟨1, 7⟩⟩ from
      ⟨"X", rfl, by decide, ⟨'X', [], rfl, rfl, rfl⟩, by native_decide⟩)
    (.braced .nil)) .nil)

example : ¬ Grammar.simpleName [⟨.word "choice", {}⟩] ⟨"choice", {}⟩ := by
  simp [Grammar.simpleName, reservedWords]

def parseDocument : IO Unit := do
  let document ← checked (Mpst.Scribble.parse "
    /* module comment */
    module a.b.Test;
    import a.Other as Other;
    type <java> \"java.lang.String\" from \"archive\" as Text;
    sig <java> \"Signal\" from \"archive\" as Notify;
    global protocol P(role A, role B, role C) {
      // A named payload and multiple recipients
      start(item: Text, a.Text) from A to B, C;
      do Other.Q(A, B);
    }
    (* nested (* comment *) works *)
    aux protocol Empty(role A) {}
  ")
  let [first, second] := document.protocols
    | throw (IO.userError "expected two protocol declarations")
  check (!first.isAux && second.isAux) "parser lost the auxiliary modifier"
  let [.transfer label payloads sender receivers, .call target roles] := first.body
    | throw (IO.userError "expected a transfer and a subprotocol call")
  check (document.name.any (·.text == "a.b.Test")) "qualified module name"
  check (document.imports.length == 1 && document.externals.length == 2) "declaration counts"
  check (second.body.isEmpty) "empty body"
  check (label.text == "start" && sender.text == "A") "transfer endpoints"
  check (receivers.map (·.text) == ["B", "C"]) "receiver list"
  check (payloads.map (·.sort.text) == ["Text", "a.Text"]) "payload sorts"
  check ((payloads.head?).any (fun field => field.name.any (·.text == "item"))) "payload binder"
  check (target.text == "Other.Q" && roles.map (·.text) == ["A", "B"]) "call arguments"
  expectError (lower document) "import resolution"

def lowerSuffix : IO Unit := do
  let type ← lowerOne "
    protocol P(role A, role B) {
      rec Again {
        choice at A {
          repeat() from A to B;
          continue Again;
        } or {
          stop() from A to B;
        }
        done() from B to A;
      }
    }"
  let .mu (.branch ⟨"A", "B", _⟩ "repeat" [] (.var index)
      (.cons "stop" [] (.branch ⟨"B", "A", _⟩ "done" [] .end .nil) .nil)) := type
    | throw (IO.userError s!"unexpected lowered choice {repr type}")
  check (index.val == 0) "expected the recursion binder"

def lowerDirectedChoices : IO Unit := do
  let nested ← lowerOne "
    protocol P(role A, role B) {
      choice at A { Foo() from A to B; } or {
        choice at A { Bar(Int) from A to B; } or { Baz() from A to B; }
        inner() from B to A;
      }
      done() from A to B;
    }"
  let .branch _ "Foo" [] done (.cons "Bar" ["Int"] left (.cons "Baz" [] right .nil)) := nested
    | throw (IO.userError "nested choice lost branch order or payloads")
  let .branch _ "inner" [] suffix .nil := left
    | throw (IO.userError "missing inner choice continuation")
  let .branch _ "done" [] .end .nil := done
    | throw (IO.userError "missing outer choice continuation")
  check (left == right && suffix == done) "choice suffixes were attached incorrectly"

  let recursive ← lowerOne "
    protocol P(role A, role B) {
      choice at A { Foo() from A to B; } or {
        rec X { Bar() from A to B; continue X; }
      }
    }"
  let .branch _ "Foo" [] .end (.cons "Bar" [] (.mu (.branch _ "Bar" [] (.var index) .nil)) .nil) := recursive
    | throw (IO.userError "recursive choice did not expose exactly one message")
  check (index.val == 0) "exposed recursive branch lost its back edge"

  expectLowerError "choice at A { m() from A to B; } or {
    choice at A { n() from A to B; } or { m(Int) from A to B; }
  }" "duplicate choice label"
  expectLowerError "choice at A { m() from A to B; } or {
    rec X { n() from A to C; continue X; }
  }" "same receiver"
  expectLowerError "choice at A { choice at B { m() from B to A; } }" "message from"
  expectLowerError "choice at A { rec X { continue X; } }" "unguarded"
  expectLowerError "choice at A {} or { n() from A to B; } m() from A to B;" "start with a message"

  let doc ← checked (Mpst.Scribble.parse "
    protocol Test2(role C, role S) {
      rec X {
        m() from C to S;
        choice at C { continue X; } or { fin() from C to S; }
      }
    }")
  let [test2] := doc.protocols | throw (IO.userError "expected Test2")
  let .recursion (.transfer _ (.choice _ (.cons _ (.jump index) (.last _ (.transfer _ .stop))))) ←
      checked (resolveProtocol test2)
    | throw (IO.userError "resolution changed a branch headed by a guarded jump")
  check (index.val == 0) "Test2 lost the enclosing binder"
  let lowered ← checked (lowerProtocol test2)
  let .mu (.branch _ "m" [] (.mu (.branch _ "m" [] (.var again)
      (.cons "fin" [] .end .nil))) .nil) := lowered.type
    | throw (IO.userError "expected an initial m followed by the recursive m/fin menu")
  check (again.val == 0) "repeating m must return to the decision, not the initial transfer"

def checkChoiceRec : IO Unit := do
  let source := include_str "../examples/ScribbleChoices/ChoiceRec.scr"
  for mode in [ProjectionMode.plain, .full] do
    let .ok [first, second, third] := compileSource source mode
      | throw (IO.userError s!"ChoiceRec failed {mode} compilation")
    check (first.machines.length == 3) "Test lost a role"
    let some client := second.machine? "C" | throw (IO.userError "missing Test2 client")
    let some initial := client.transitions.find? (·.source == client.machine.start.val)
      | throw (IO.userError "missing initial m")
    let loop := initial.target
    check (initial.label == "m" && initial.source != loop &&
      client.transitions.length == 3 &&
      client.transitions.contains ⟨loop, loop, .send, "S", "m", []⟩ &&
      client.transitions.any (fun e => e.source == loop && e.label == "fin" &&
        !client.transitions.any (·.source == e.target))) "wrong Test2 loop or exit"
    let some x := third.machine? "X" | throw (IO.userError "missing Test3 sender")
    let some y := third.machine? "Y" | throw (IO.userError "missing Test3 receiver")
    let start := x.machine.start.val
    let some edge := x.transitions.find? (·.label == "m2")
      | throw (IO.userError "missing m2")
    let some back := x.transitions.find? (·.label == "end")
      | throw (IO.userError "missing end")
    let inner := edge.target
    let decision := back.target
    let expected := [(start, "m1", start), (start, "m2", inner), (inner, "end", decision),
      (decision, "m1", start), (decision, "m2", inner), (decision, "end", decision)]
    check (x.machine.size == 3 && y.machine.size == 3 &&
        x.transitions.length == 6 && y.transitions.length == 6 &&
        expected.all fun (i, l, j) =>
          x.transitions.contains ⟨i, j, .send, "Y", l, []⟩ &&
          y.transitions.contains ⟨i, j, .receive, "X", l, []⟩) "wrong Test3 menu or back edge"
  expectLowerError "rec X { m() from A to B;
    choice at A { continue X; } or { m() from A to B; n() from A to B; }
  }" "duplicate choice label"
  expectLowerError "rec X { m() from A to B;
    choice at A { continue X; } or { n() from A to C; }
  }" "same receiver"
  expectLowerError "rec X { m() from B to A;
    choice at A { continue X; } or { n() from A to B; }
  }" "message from"
  expectLowerError "rec X { m() from A to B;
    choice at A { choice at B { continue X; } } or { n() from A to B; }
  }" "message from"

def lowerBinders : IO Unit := do
  let type ← lowerOne "
    protocol P(role A, role B) {
      rec Outer {
        begin() from A to B;
        rec Inner {
          choice at A {
            loopInner() from A to B;
            continue Inner;
          } or {
            loopOuter() from A to B;
            continue Outer;
          }
        }
      }
    }"
  let .mu (.branch _ "begin" [] (.mu (.branch _ "loopInner" [] (.var inner)
      (.cons "loopOuter" [] (.var outer) .nil))) .nil) := type
    | throw (IO.userError s!"unexpected de Bruijn indices {repr type}")
  check (inner.val == 0 && outer.val == 1) "expected distinct inner and outer binders"

def checkDialects : IO Unit := do
  let body := "global protocol P(role A, role B) { Ping() from A to B; }"
  let connection := "(*# Connection #*)" ++ body
  let (selected, _, _) ← checked (tokenizeDialect connection)
  check (selected == .connection) "explicit connection dialect"
  expectError (Mpst.Scribble.parse connection) "Connection"
  expectError (tokenize ("(*# CrashStop #*)" ++ connection)) "only one"
  let marked := "// header\n (*# CrashStop #*)\n" ++ body
  let (dialect, tokens, _) ← checked (tokenizeDialect marked)
  check (dialect == .crashStop && tokens[0]?.map (·.pos) == some ⟨3, 1⟩) "dialect and positions"
  let _ ← checked (Mpst.Scribble.parse ("(*# Classical #*)" ++ body))
  let (defaultDialect, _, _) ← checked (tokenizeDialect
    "(* nested (*# CrashStop #*) *) \"(*# CrashStop #*)\"")
  check (defaultDialect == .classical) "comments and strings must not select dialects"
  expectError (Mpst.Scribble.parse marked) "CrashStop"
  for result in [(projectSource marked).map (fun _ => ()), (compileSource marked).map (fun _ => ())] do
    match result with
    | .error e => check ((toString e).contains "CrashStop") (toString e)
    | .ok _ => throw (IO.userError "classical pipeline accepted CrashStop")
  expectError (tokenize "(*# Classical #*) (*# CrashStop #*)") "only one"
  expectError (tokenize "(*# CrashStop #*) (*# CrashStop #*)") "only one"
  expectError (tokenize "(*# Unknown #*)") "dialect name"
  expectError (tokenize "(*# CrashStop, Classical #*)") "dialect name"
  expectError (tokenize "(*# CrashStop *)") "close dialect"
  expectError (tokenize (body ++ "(*# CrashStop #*)")) "precede"

def lexSource : IO Unit := do
  let (tokens, eof) ← checked (tokenize "(* outer (* inner *) (*) *)\n\"a\\\"b\\\\c\"")
  let [⟨.quoted decoded, pos⟩] := tokens.toList
    | throw (IO.userError "expected one quoted token")
  check (decoded == "a\"b\\c") "decoded quote and backslash"
  check (pos == ⟨2, 1⟩ && eof == ⟨2, 10⟩) "quoted token and end positions"
  let (words, finish) ← checked (tokenize "/* /* //*/A(*) ignore *)\nB(*) eof")
  let [⟨.word "A", a⟩, ⟨.word "B", b⟩] := words.toList
    | throw (IO.userError "C blocks must close at the first */ and (*) must skip to newline or EOF")
  check (a == ⟨1, 11⟩ && b == ⟨2, 1⟩ && finish == ⟨2, 9⟩) "comment positions"
  expectError (tokenize "(* outer (*)") "unterminated block comment"
  expectError (tokenize "\"a") "unterminated quoted string"
  expectError (tokenize "\"a\\n\"") "expected an escaped quote or backslash"

def diagnostics : IO Unit := do
  expectLowerError "msg() from A to B, C;" "single receiver"
  expectLowerError "msg() from A to A;" "must be distinct"
  expectLowerError "msg() from A to Unknown;" "undeclared role"
  expectLowerError "choice at A {} or { yes() from A to B; }" "start with a message"
  expectLowerError "choice at A { m() from A to B; } or { m(Int) from A to B; }"
    "duplicate choice label"
  expectLowerError "choice at A { m() from A to B; } or { n() from A to C; }" "same receiver"
  expectLowerError "choice at A { m() from B to A; }" "start with a message from"
  expectLowerError "continue X;" "unbound"
  expectLowerError "rec X { continue X; }" "unguarded"
  expectLowerError "rec X { m() from A to B; rec X { continue X; } }" "unguarded"
  expectLowerError "rec X {} m() from A to B;" "following continuation"
  expectLowerError "rec X { m() from A to B; } do P(B, A, C);" "following continuation"
  expectLowerError "do Q(A, B);" "unknown protocol"
  expectError (Mpst.Scribble.parse "module Test; /* broken") "unterminated block comment"
  expectError (Mpst.Scribble.parse "module Test; }") "expected 'protocol'"
  match Mpst.Scribble.parse "protocol P(role A, role B) {\n  m() from A to B\n}" with
  | .error diagnostic =>
    check (diagnostic.pos == ⟨3, 1⟩ && diagnostic.message == "expected ';'") (toString diagnostic)
  | .ok _ => throw (IO.userError "missing semicolon was accepted")

end MpstTests
