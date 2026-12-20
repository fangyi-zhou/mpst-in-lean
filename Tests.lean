import Mpst.Process.SyncSafety
import Mpst.Scoped.FullProjection
import Mpst.Scoped.Projection
import Mpst.Scoped.CompiledTraces
import Mpst.Scoped.RegularMerge
import Mpst.Scribble.Grammar
import Mpst.Scribble.Parser
import Mpst.Scribble.Lower
import Mpst.Scribble.Pipeline
import Mpst.Theory.CompileCfsm

open Mpst.Scribble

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

example :
    Mpst.Scoped.Term.rename Fin.succ (.mu (.var 1) : Mpst.Scoped.Term Unit Unit Unit 1) =
      (.mu (.var 2) : Mpst.Scoped.Term Unit Unit Unit 2) := rfl

example :
    Mpst.Scoped.Term.unfold (.var 0 : Mpst.Scoped.Term Unit Unit Unit 1) =
      (.mu (.var 0) : Mpst.Scoped.Term Unit Unit Unit 0) := rfl

private def firstSend : Mpst.Communication (Fin 2) String Unit := ⟨0, 1, by decide, "first", []⟩
private def secondSend : Mpst.Communication (Fin 2) String Unit := ⟨0, 1, by decide, "second", []⟩

open Mpst.Scoped.Async in
example : Traces
    (Mpst.Scoped.Global.message firstSend (Mpst.Scoped.Global.message secondSend .end))
    [⟨.send, firstSend⟩, ⟨.send, secondSend⟩, ⟨.receive, firstSend⟩, ⟨.receive, secondSend⟩] :=
  ⟨.end, .cons .sendHead
    (.cons (.underPendingHead (by decide) .sendHead)
      (.cons .receiveHead (.cons .receiveHead .empty)))⟩

open Mpst.Scoped.Async in
example (after : State (Fin 2) String Unit 0) :
    ¬ Step ⟨.receive, secondSend⟩
      (.branch (.pending (Mpst.Scoped.Global.channel firstSend) 0) "first" []
        (.branch (.pending (Mpst.Scoped.Global.channel secondSend) 0) "second" [] .end .nil) .nil)
      after := by
  intro step
  have different := (receive_pending_head (by rfl) step).2.1
  change "second" = "first" at different
  exact (by decide : "second" ≠ "first") different

private def repeatingGlobal : Mpst.Scoped.Global (Fin 2) String Unit 0 :=
  .mu (Mpst.Scoped.Global.message firstSend (.var 0))

private def repeatingEndpoints (role : Fin 2) : Mpst.Scoped.Local (Fin 2) String Unit 0 :=
  if role = 0 then .mu (.branch (.send, 1) "first" [] (.var 0) .nil)
  else .mu (.branch (.receive, 0) "first" [] (.var 0) .nil)

private theorem twoRoles (role : Fin 2) : role = 0 ∨ role = 1 := by
  have bound := role.isLt
  have values : role.val = 0 ∨ role.val = 1 := by omega
  exact values.imp Fin.ext Fin.ext

private theorem repeatingProject (role : Fin 2) :
    Mpst.Scoped.Global.project role repeatingGlobal = some (repeatingEndpoints role) := by
  rcases twoRoles role with rfl | rfl <;> rfl

private theorem repeatingCompiles (role : Fin 2) :
    ∃ machine, Mpst.Cfsm.compileLocal role (repeatingEndpoints role) = .ok machine := by
  rcases twoRoles role with rfl | rfl <;> exact ⟨_, rfl⟩

private noncomputable def repeatingMachines : Mpst.Cfsm.Network 2 (String × List Unit) :=
  fun role => Classical.choose (repeatingCompiles role)

open Mpst Mpst.Scoped.Async in
example :
    let send := Event.toCfsm ⟨.send, firstSend⟩
    ∃ after, Run Cfsm.Step [send, send] (Cfsm.initial repeatingMachines) after := by
  exact (compiled_traces_iff repeatingProject (fun role => Classical.choose_spec (repeatingCompiles role))
    [⟨.send, firstSend⟩, ⟨.send, firstSend⟩]).mp
      ⟨_, .cons (.unfold .sendHead) (.cons (.underPendingHead (by decide) (.unfold .sendHead)) .empty)⟩

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked (result : Except Diagnostic α) : IO α :=
  match result with
  | .ok value => pure value
  | .error diagnostic => throw (IO.userError (toString diagnostic))

private def lowerOne (source : String) : IO (ScopedGlobalType 0) := do
  let document ← checked (Mpst.Scribble.parse source)
  let [protocol] ← checked (lower document)
    | throw (IO.userError "expected one protocol")
  pure protocol.type

private def expectError (result : Except Diagnostic α) (fragment : String) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"expected an error containing '{fragment}'")
  | .error diagnostic =>
    check (diagnostic.message.contains fragment) (toString diagnostic)

private def expectLowerError (body fragment : String) : IO Unit := do
  let document ← checked (Mpst.Scribble.parse
    s!"global protocol P(role A, role B, role C) \{ {body} }")
  expectError (lower document) fragment

private def parseDocument : IO Unit := do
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

private def lowerSuffix : IO Unit := do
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

private def lowerDirectedChoices : IO Unit := do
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

private def checkChoiceRec : IO Unit := do
  let source := include_str "examples/ScribbleChoices/ChoiceRec.scr"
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

private def lowerBinders : IO Unit := do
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

private def checkDialects : IO Unit := do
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

private def lexSource : IO Unit := do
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

private def projectChoices : IO Unit := do
  let uniform ← lowerOne "
    protocol P(role A, role B, role C) {
      choice at A {
        yes() from A to B;
        notify(Int) from B to C;
      } or {
        no() from A to B;
        notify(Int) from B to C;
      }
    }"
  let some (.branch (.send, "B") "yes" [] .end (.cons "no" [] .end .nil)) :=
    Mpst.Scoped.Global.project "A" uniform
    | throw (IO.userError "expected a two-label selection")
  let some (.branch (.receive, "B") "notify" ["Int"] .end .nil) :=
    Mpst.Scoped.Global.project "C" uniform
    | throw (IO.userError "expected identical continuation to merge")
  let differing ← lowerOne "
    protocol P(role A, role B, role C) {
      choice at A {
        yes() from A to B;
        accept() from B to C;
      } or {
        no() from A to B;
        decline() from B to C;
      }
    }"
  check ((Mpst.Scoped.Global.project "C" differing).isNone) "plain merge accepted different continuations"

private def projectRecursion : IO Unit := do
  let globalType ← lowerOne "
    protocol P(role A, role B, role C) {
      rec Loop {
        choice at A {
          again() from A to B;
          continue Loop;
        } or {
          done() from A to B;
        }
      }
    }"
  let some (.mu (.branch (.send, "B") "again" [] (.var index) (.cons "done" [] .end .nil))) :=
    Mpst.Scoped.Global.project "A" globalType
    | throw (IO.userError "expected recursive sender projection")
  check (index.val == 0) "expected a back edge to the projected binder"
  let some (.mu (.branch (.receive, "A") "again" [] (.var _) (.cons "done" [] .end .nil))) :=
    Mpst.Scoped.Global.project "B" globalType
    | throw (IO.userError "expected recursive receiver projection")
  let some .end := Mpst.Scoped.Global.project "C" globalType
    | throw (IO.userError "expected an unobservable recursion to project to end")

  let nested ← lowerOne "
    protocol P(role A, role B, role C) {
      rec Outer {
        before() from A to C;
        rec Inner {
          hidden() from A to B;
          continue Outer;
        }
      }
    }"
  let some (.mu (.branch (.receive, "A") "before" [] (.var index) .nil)) :=
    Mpst.Scoped.Global.project "C" nested
    | throw (IO.userError "the invisible inner binder should preserve the jump to the outer binder")
  check (index.val == 0) "expected the jump to be reindexed after removing the inner binder"

  let incompatible ← lowerOne "
    protocol P(role A, role B, role C) {
      rec Again {
        choice at A {
          left() from A to B;
          first() from B to C;
          continue Again;
        } or {
          right() from A to B;
          second() from B to C;
          continue Again;
        }
      }
    }"
  check ((Mpst.Scoped.Global.project "C" incompatible).isNone) "recursive plain merge accepted different continuations"

  let unguarded : ScopedGlobalType 0 := .mu (.var 0)
  check ((Mpst.Scoped.Global.project "A" unguarded).isNone) "expected unguarded global recursion to be rejected"

private def checkControlGraph : IO Unit := do
  let globalType ← lowerOne "
    protocol P(role A, role B, role C, role D) {
      rec Outer {
        enter() from A to B;
        rec Inner {
          choice at C {
            again() from C to D;
            continue Inner;
          } or {
            back() from C to D;
            continue Outer;
          }
        }
      }
    }"
  let .ok graph := Mpst.Scoped.Control.compile globalType
    | throw (IO.userError "scoped global type failed to compile to a control graph")
  check (graph.size == 2) "recursion should allocate no silent control nodes"
  let .branch channel enter [] _ := graph.head graph.start
    | throw (IO.userError "missing first communication in control graph")
  check (channel.sender == "A" && channel.receiver == "B" && enter.label == "enter")
    "control graph changed the first communication"
  let .branch channel again [back] _ := graph.head enter.next
    | throw (IO.userError "missing inner choice in control graph")
  check (channel.sender == "C" && channel.receiver == "D" && again.label == "again" && back.label == "back")
    "control graph changed the inner choice"
  check (again.next == enter.next && back.next == graph.start && enter.next != graph.start)
    "control graph captured the wrong recursion binder"
  let unguarded : ScopedGlobalType 0 := .mu (.var 0)
  let .error (.unguardedVariable 0) := Mpst.Scoped.Control.compile unguarded
    | throw (IO.userError "control graph accepted an unguarded recursion")
  pure ()

private def checkObservableHeads : IO Unit := do
  let globalType ← lowerOne "
    protocol P(role A, role B, role C, role D, role Idle) {
      rec Loop {
        choice at A {
          stay() from A to B;
          continue Loop;
        } or {
          leave() from A to B;
          notify() from C to D;
        }
      }
    }"
  let .ok graph := Mpst.Scoped.Control.compile globalType
    | throw (IO.userError "head-readiness test protocol failed to compile")
  check (graph.start ∈ graph.absentStates "Idle" && graph.start ∉ graph.blockedStates "Idle")
    "an invisible loop with an absent role should terminate locally"
  check (graph.start ∉ graph.absentStates "C" && graph.start ∈ graph.blockedStates "C")
    "a hidden cycle can block a role that participates on an exit"
  check (graph.start ∉ graph.blockedStates "A")
    "a role directly involved in the first offer should be able to act"

  let some [.end] := graph.frontiers "Idle" graph.start
    | throw (IO.userError "an absent role should expose end")
  check ((graph.frontiers "C" graph.start).isNone) "a blocked role should have no finite frontier"

private def checkHeadFrontiers : IO Unit := do
  let globalType ← lowerOne "
    protocol P(role A, role B, role C, role D) {
      choice at A {
        left() from A to B;
        sent(Int) from C to D;
      } or {
        right() from A to B;
        received(String) from C to D;
      }
    }"
  let .ok graph := Mpst.Scoped.Control.compile globalType
    | throw (IO.userError "frontier test protocol failed to compile")
  let some [.choice .receive "C" sent [], .choice .receive "C" received []] :=
    graph.frontiers "D" graph.start
    | throw (IO.userError "hidden choice should expose both receiver menus")
  check (sent.label == "sent" && sent.sorts == ["Int"] &&
    received.label == "received" && received.sorts == ["String"] && sent.next != received.next)
    "hidden exposure changed a label, payload, or branch target"

private def checkFullProjection : IO Unit := do
  let source := "
    protocol P(role A, role B, role C, role D) {
      choice at B {
        left() from B to C;
        go() from A to D;
        left() from B to D;
        answerL(Int) from D to A;
      } or {
        right() from B to C;
        go() from A to D;
        right() from B to D;
        answerR(String) from D to A;
      }
    }"
  let globalType ← lowerOne source
  let .error (.projection "P" "A" .plain) := projectSource source .plain
    | throw (IO.userError "pipeline should report the failing plain projection")
  let .ok [_] := compileSource source
    | throw (IO.userError "pipeline should compile with full projection by default")
  check ((Mpst.Scoped.Global.project "A" globalType).isNone)
    "plain projection unexpectedly merged the hidden choice"
  for role in ["A", "B", "C", "D"] do
    check ((Mpst.Scoped.Global.projectFull role globalType).isSome)
      ("full projection failed for " ++ role)
  let .ok globalGraph := Mpst.Scoped.Control.compile globalType
    | throw (IO.userError "full projection regression failed to compile")
  let some [.choice .send "D" leftGo [], .choice .send "D" rightGo []] :=
    globalGraph.frontiers "A" globalGraph.start
    | throw (IO.userError "expected both hidden branches to expose the shared send")
  for (target, label) in [(leftGo.next, "answerL"), (rightGo.next, "answerR")] do
    let some continuation := globalGraph.projectAt "A" target
      | throw (IO.userError "singleton continuation failed to project")
    let .choice .receive "D" answer [] := continuation.head continuation.start
      | throw (IO.userError "expected a different singleton menu after each shared send")
    check (answer.label == label) "the shared outputs must have different singleton continuations"
  let some endpoint := globalGraph.projectFull "A"
    | throw (IO.userError "could not merge equal sends with different continuations")
  let .choice .send "D" go [] := endpoint.head endpoint.start
    | throw (IO.userError "full projection changed the shared output menu")
  let .choice .receive "D" left [right] := endpoint.head go.next
    | throw (IO.userError "full projection failed to merge inputs after the shared output")
  check (go.label == "go" && left.label == "answerL" && left.sorts == ["Int"] &&
    right.label == "answerR" && right.sorts == ["String"])
    "full projection changed a label or payload signature"

  let recursive ← lowerOne "
    protocol P(role A, role B, role C, role D) {
      choice at B {
        left() from B to C;
        left() from B to D;
        rec LoopL {
          one() from D to A;
          continue LoopL;
        }
      } or {
        right() from B to C;
        right() from B to D;
        rec LoopR {
          two() from D to A;
          continue LoopR;
        }
      }
    }"
  let .ok recursiveGraph := Mpst.Scoped.Control.compile recursive
    | throw (IO.userError "recursive full projection regression failed to compile")
  let some receiver := recursiveGraph.projectFull "A"
    | throw (IO.userError "recursive hidden choice failed to merge")
  let .choice .receive "D" one [two] := receiver.head receiver.start
    | throw (IO.userError "full projection lost a recursive input")
  for (label, loop) in [("one", one.next), ("two", two.next)] do
    let .choice .receive "D" edge [] := receiver.head loop
      | throw (IO.userError "full projection merged unrelated recursive targets")
    check (edge.label == label && @decide (edge.next = loop) (receiver.stateEq edge.next loop)) "full projection changed a lexical back edge"

  let prunable ← lowerOne "
    protocol P(role A, role B, role C, role D) {
      choice at A {
        left() from A to B;
        choice at C {
          x() from C to D;
          done() from C to A;
          done() from C to B;
        } or {
          y() from C to D;
          done() from C to A;
          done() from C to B;
        }
      } or {
        right() from A to B;
        choice at C {
          x() from C to D;
          done() from C to A;
          done() from C to B;
        } or {
          y() from C to D;
          done() from C to B;
          done() from C to A;
        }
      }
    }"
  check ((Mpst.Scoped.Global.projectFull "C" prunable).isNone)
    "full projection pruned the incompatible continuation of a shared send"

/-- The long loop in νScr's test100NoAss reaches through 88 reified binders.
Check the entire graph without relying on a wall-clock threshold. -/
private def checkDeepProjection : IO Unit := do
  let pair := "hello(int) from C to S; hello(int) from S to C; "
  let source := "protocol P(role S, role C) { " ++ pair ++ "rec Loop { " ++
    String.join (List.replicate 44 pair) ++ "continue Loop; } }"
  let .ok [full] := compileSource source .full
    | throw (IO.userError "full projection failed on a long loop")
  let .ok [plain] := compileSource source .plain
    | throw (IO.userError "plain projection failed on a long loop")
  for name in ["C", "S"] do
    let some actual := full.machine? name | throw (IO.userError "missing full endpoint")
    let some expected := plain.machine? name | throw (IO.userError "missing plain endpoint")
    check (actual.machine.size == 90 && actual.machine.start.val == 0 &&
      actual.transitions.length == 90 && actual.transitions == expected.transitions &&
      actual.transitions.any (fun edge => edge.source == 89 && edge.target == 2))
      s!"incorrect deep back edge or transitions for {name}"

private def compileRecursiveEndpoint : IO Unit := do
  let localType : Mpst.Scoped.Local (Fin 2) String String 0 :=
    .mu (.branch (.send, 1) "start" []
      (.mu (.branch (.receive, 1) "ack" ["Int"] (.var 1) .nil)) .nil)
  let .ok machine := Mpst.Cfsm.compileLocal 0 localType
    | throw (IO.userError "guarded local type failed to compile")
  let some (start, send, next) := machine.edges.find? (fun edge => edge.2.1.message.1 == "start")
    | throw (IO.userError "expected a start edge")
  let some (returned, receive, back) := machine.edges.find? (fun edge => edge.2.1.message.1 == "ack")
    | throw (IO.userError "expected an ack edge")
  check (machine.edges.length == 2) "expected exactly two finite control edges"
  check (machine.size == 2 && machine.start.val == 0) "unexpected control states"
  check (start.val == 0 && next.val == 1 && returned.val == 1 && back.val == 0) "missing back edge"
  check (decide (send.direction = .send ∧ receive.direction = .receive)) "wrong event directions"
  check (send.message == ("start", []) && receive.message == ("ack", ["Int"])) "lost messages"
  let unguarded : Mpst.Scoped.Local (Fin 2) String String 0 := .mu (.var 0)
  let .error (.unguardedVariable 0) := Mpst.Cfsm.compileLocal 0 unguarded
    | throw (IO.userError "expected an unguarded variable error")
  pure ()

private def loopGraph (direction : Mpst.Direction) (label : String) :
    Mpst.Scoped.Local.Graph (Fin 2) String Unit where
  State := Unit
  states := [()]
  allStates := by intro state; cases state; exact List.mem_cons_self
  stateEq := inferInstance
  start := ()
  head _ := .choice direction 1 ⟨label, [], ()⟩ []

private def checkGraphMerge : IO Unit := do
  let some merged := Mpst.Scoped.Local.mergeGraphs (loopGraph .receive "a") (loopGraph .receive "b")
    | throw (IO.userError "failed to merge disjoint recursive inputs")
  let .choice .receive _ a [b] := merged.head merged.start
    | throw (IO.userError "expected the union of recursive input labels")
  let labels := fun state => (merged.head state).alternatives.map (·.label)
  check (a.label == "a" && b.label == "b") "wrong labels in the merged input choice"
  check (labels a.next == ["a"] && labels b.next == ["b"]) "merge redirected an operand back edge"
  let .ok machine := Mpst.Cfsm.compileLocal 0 (merged.reify merged.start)
    | throw (IO.userError "reified merge did not compile")
  let outgoing := fun state => machine.edges.filter (fun edge => edge.1 == state)
  let [(_, aEvent, aLoop), (_, bEvent, bLoop)] := outgoing machine.start
    | throw (IO.userError "reification lost an initial input")
  check (aEvent.message.1 == "a" && bEvent.message.1 == "b") "reification changed the initial labels"
  for (label, loop) in [("a", aLoop), ("b", bLoop)] do
    let [(_, event, back)] := outgoing loop
      | throw (IO.userError "reification mixed the independent operand loops")
    check (event.message.1 == label && back == loop) "reification captured the wrong operand binder"
  check ((Mpst.Scoped.Local.mergeGraphs (loopGraph .send "a") (loopGraph .send "b")).isNone)
    "half merge must reject inconsistent output label sets"

private def checkScribblePipeline : IO Unit := do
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

private def checkCalls : IO Unit := do
  let source := include_str "examples/Calls.scr"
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

private def checkNumericLabels : IO Unit := do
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

def main : IO Unit := do
  checkNumericLabels
  checkCalls
  lexSource
  checkDialects
  parseDocument
  lowerSuffix
  lowerDirectedChoices
  checkChoiceRec
  lowerBinders
  projectChoices
  projectRecursion
  checkControlGraph
  checkObservableHeads
  checkHeadFrontiers
  checkFullProjection
  checkScribblePipeline
  checkDeepProjection
  compileRecursiveEndpoint
  checkGraphMerge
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
  IO.println "Scribble frontend and MPST projection tests passed"

namespace Mpst.Process.Sync.SafetyExample

/-- Both participants send first. No receiver is listening, so communication
compatibility holds vacuously even though the session is stuck. -/
private def bothSend : Scoped.Async.Endpoints 2 String Unit :=
  fun role => .branch (.send, 1 - role) "Hello" [] .end .nil

private def programs : Programs 2 String (fun _ : Unit => Unit) :=
  fun role => .send (1 - role) ⟨"Hello", [], ()⟩ .stop

private theorem blocked {action next} (move : typeStep action bothSend next) : False := by
  cases move.receive

private theorem safe : CommunicationSafe bothSend := by
  intro _ _ run
  cases run with
  | empty =>
    rintro _ _ _ _ _ ⟨_, _, _, receive⟩
    cases receive
  | cons move _ => exact (blocked move).elim

example : ¬ DeadlockFree bothSend := by
  intro free
  rcases free [] _ .empty with done | ⟨_, _, move⟩
  · cases done 0
  · exact blocked move

private theorem typed : TypedWith CommunicationSafe programs bothSend :=
  ⟨fun _ => .send .here .stop, safe⟩

example : RendezvousCompatible programs ∧ CanGetStuck programs := by
  refine ⟨typed.no_mismatch (always_invariant OutputCompatible) .empty,
    [], programs, .empty, ?_, ?_⟩
  · intro done
    cases done 0
  · intro _ _ move
    obtain ⟨_, moved, _⟩ := step_preservation move typed.typed
    exact blocked moved

/-- The sender can choose either label. Only true can synchronise, and
that rendezvous terminates. Existential progress misses the bad choice. -/
private def extraOutput : Scoped.Async.Endpoints 2 Bool Unit :=
  fun role => if role = 0 then .branch (.send, 1) true [] .end (.cons false [] .end .nil)
    else .branch (.receive, 0) true [] .end .nil

private def link : Cfsm.Channel 2 := ⟨0, 1, by decide⟩

example : ¬ CommunicationSafe extraOutput := by
  intro compatible
  obtain ⟨_, received⟩ := compatible [] _ .empty link false [] .end (.selectTail .here)
    ⟨true, [], .end, .selectHead⟩
  cases received with
  | selectTail selected => cases selected

private theorem finishes {role dir peer label sorts next}
    (move : Scoped.Local.Step dir peer label sorts (extraOutput role) next) :
    Scoped.Local.Exposes next .end := by
  unfold extraOutput at move
  split at move
  · cases move with
    | selectHead => exact .end
    | selectTail selected =>
      cases selected with
      | here => exact .end
      | there impossible => cases impossible
  · cases move with
    | selectHead => exact .end
    | selectTail selected => cases selected

example : DeadlockFree extraOutput := by
  intro _ _ path
  cases path with
  | empty =>
    refine .inr ⟨(link, true, []), fun _ => .end, .selectHead, .selectHead, ?_⟩
    simp [link]
  | @cons action _ middle _ _ move tail =>
    have done : TypeSuccessful middle := by
      intro role
      by_cases hs : role = action.1.sender
      · subst role
        exact finishes move.send
      by_cases hr : role = action.1.receiver
      · subst role
        exact finishes move.receive
      have := action.1.distinct
      omega
    cases tail with
    | empty => exact .inl done
    | cons more _ =>
      obtain ⟨_, exposed, head⟩ := more.send.exposes
      cases exposed.unique (done _)
      cases head

end Mpst.Process.Sync.SafetyExample
