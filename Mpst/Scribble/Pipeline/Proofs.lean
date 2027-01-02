import Mpst.Scribble.Pipeline.Compiler
import Mpst.Scoped.Fifo.CompiledTraces
import Mpst.Process.Sync.Projection

namespace Mpst.Scribble

open Scoped

/-- The type of the public network fixes the owner of every compiled endpoint.
The executable projection and compilation witnesses discharge both hypotheses. -/
theorem CompiledProtocol.traces_iff (c : CompiledProtocol)
    (trace : List (Async.Event c.table.Role String String)) :
    Async.Traces c.type trace ↔ ∃ after, Run Cfsm.Step (trace.map Async.Event.toCfsm)
      (Cfsm.initial c.network) after := by
  have projected := c.projected
  cases mode : c.mode with
  | plain =>
    rw [mode] at projected
    exact Async.compiled_traces_iff (endpoints := fun i => c.locals[i]) projected c.compiled trace
  | full =>
    rw [mode] at projected
    exact Async.full_compiled_traces_iff (endpoints := fun i => c.locals[i]) projected c.compiled trace

theorem ProjectedProtocol.typeSafe (p : ProjectedProtocol) (full : p.mode = .full) :
    Process.Sync.TypeSafe (fun i : p.table.Role => p.locals[i]) := by
  have projected := p.projected
  rw [full] at projected
  exact Process.Sync.typeSafe_of_projectFull (global := p.type) projected

end Mpst.Scribble
