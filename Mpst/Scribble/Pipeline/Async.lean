import Mpst.Scribble.Semantics.IndexedAsync
import Mpst.Scribble.Pipeline.Proofs

namespace Mpst.Scribble

open Scoped

/-- Source and FIFO network agree on every indexed finite prefix, including
prefixes ending with pending sends. The certificate fixes the role table. -/
theorem CompiledProtocol.source_traces_iff (c : CompiledProtocol) {p : Protocol}
    (h : c.toIndexedProtocol.From p) (events : List (Async.Event c.table.Role String String)) :
    p.AsyncTraces (events.map c.table.event) ↔
      ∃ after, Run Cfsm.Step (events.map Async.Event.toCfsm) (Cfsm.initial c.network) after :=
  (h.async_traces_iff events).trans (c.traces_iff events)

/-- The same comparison over arbitrary source names. Successful source
runs themselves supply the indices, even for non-alphabetical role tables. -/
theorem CompiledProtocol.named_source_traces_iff (c : CompiledProtocol) {p : Protocol}
    (h : c.toIndexedProtocol.From p) (trace : List (Surface.Async.Event String)) :
    p.AsyncTraces trace ↔ ∃ events : List (Surface.Async.Event c.table.Role),
      events.map c.table.event = trace ∧
      ∃ after, Run Cfsm.Step (events.map Async.Event.toCfsm) (Cfsm.initial c.network) after := by
  constructor
  · intro run
    obtain ⟨events, same, path⟩ := h.index_async_trace run
    exact ⟨events, same, (c.traces_iff events).mp path⟩
  · rintro ⟨events, rfl, path⟩
    exact (c.source_traces_iff h events).mpr path

/-- Start with a trace in the machine alphabet and recover its source names. -/
theorem CompiledProtocol.fifo_traces_iff (c : CompiledProtocol) {p : Protocol}
    (h : c.toIndexedProtocol.From p) (trace : List (Async.FifoEvent c.table.names.size String String)) :
    p.AsyncTraces (trace.map (c.table.event ∘ Async.Event.ofCfsm)) ↔
      ∃ after, Run Cfsm.Step trace (Cfsm.initial c.network) after := by
  simpa [List.map_map, Function.comp_def] using
    c.source_traces_iff h (trace.map Async.Event.ofCfsm)

end Mpst.Scribble
