import Mpst.Scribble.Pipeline.Proofs

namespace ScribbleChoices

open Mpst Mpst.Scribble Mpst.Process.Sync

/-- Select Test2 from the same input used by the CLI. -/
private def test2? : Option Protocol := do
  let doc ← (Scribble.parse (include_str "ChoiceRec.scr")).toOption
  doc.protocols.find? (·.name.text == "Test2")

private def test2 : Protocol := test2?.get (by native_decide)

private def result := (test2.compile .full).toOption
private opaque checked : {out : CompiledProtocol // out.toIndexedProtocol.From test2 ∧ out.mode = .full} :=
  result.get (by native_decide)
private abbrev system := checked.val

/-- The source comparison uses names recovered from the actual role table. -/
example (trace : List (ActionOf system.table.Role)) :
    test2.Traces (trace.map system.table.action) ↔ ∃ after, Run Scoped.Global.Step trace system.type after :=
  checked.property.1.traces_iff trace

/-- Full projection covers every output at a ready rendezvous. -/
example {after trace}
    (run : Run typeStep trace (fun i : system.table.Role => system.locals[i]) after) :
    OutputCompatible after :=
  (system.typeSafe checked.property.2 trace after run).1

/-- The very same indexed global and generated network admit the same FIFO traces. -/
example (events : List (Scoped.Async.Event system.table.Role String String)) :
    Scoped.Async.Traces system.type events ↔
      ∃ after, Run Cfsm.Step (events.map Scoped.Async.Event.toCfsm) (Cfsm.initial system.network) after :=
  system.traces_iff events

end ScribbleChoices
