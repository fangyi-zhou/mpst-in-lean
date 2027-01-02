import MpstTests.Support
import Mpst.Scoped.Merge.RegularMerge

open Mpst.Scribble

namespace MpstTests

/-- The long loop in νScr's test100NoAss reaches through 88 reified binders.
Check the entire graph without relying on a wall-clock threshold. -/
def checkDeepProjection : IO Unit := do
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

def compileRecursiveEndpoint : IO Unit := do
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

def checkGraphMerge : IO Unit := do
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

end MpstTests
