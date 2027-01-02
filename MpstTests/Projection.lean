import MpstTests.Support

open Mpst.Scribble

namespace MpstTests

def projectChoices : IO Unit := do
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

def projectRecursion : IO Unit := do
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

def checkControlGraph : IO Unit := do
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

def checkObservableHeads : IO Unit := do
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

def checkHeadFrontiers : IO Unit := do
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

def checkFullProjection : IO Unit := do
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

end MpstTests
