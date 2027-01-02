import Mpst.Process.Core.Network
import Mpst.Scoped.Fifo.CompiledTraces

namespace Mpst.Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

def Event.toGlobal (event : Event n Label Value) : Scoped.Async.Event (Fin n) Label SortName :=
  Scoped.Async.Event.ofCfsm event.erase

private theorem local_traces_of_run {endpoints : Scoped.Async.Endpoints n Label SortName}
    {programs : Programs n Label Value} {trace : List (Event n Label Value)}
    {after : Configuration n Label Value} (typed : ∀ role, Typed (programs role) (endpoints role))
    (run : Run Configuration.step trace (Configuration.initial programs) after) :
    Scoped.Async.Configuration.traces (Scoped.Async.Configuration.initial endpoints)
      ((trace.map Event.toGlobal).map Scoped.Async.Event.toCfsm) := by
  obtain ⟨residual, moved, _⟩ :=
    Configuration.run_preservation run (Configuration.initial_implements typed)
  exact ⟨residual, by simpa [List.map_map, Function.comp_def, Event.toGlobal] using moved⟩

/-- When full projection succeeds, a network implementing the projected types
can only produce finite communication traces allowed by the global type. -/
theorem global_traces_of_run [DecidableEq Label] [DecidableEq SortName]
    {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Scoped.Async.Endpoints n Label SortName} {programs : Programs n Label Value}
    {trace : List (Event n Label Value)} {after : Configuration n Label Value}
    (projected : ∀ role, Scoped.Global.projectFull role global = some (endpoints role))
    (typed : ∀ role, Typed (programs role) (endpoints role))
    (run : Run Configuration.step trace (Configuration.initial programs) after) :
    Scoped.Async.Traces global (trace.map Event.toGlobal) := by
  exact (Scoped.Async.half_global_local_traces_iff
    (Scoped.Global.projectFull_initial_configuration projected)).mpr (local_traces_of_run typed run)

/-- Plain projection also gives finite-trace conformance for its fragment. -/
theorem plain_global_traces_of_run [DecidableEq Label] [DecidableEq SortName]
    {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Scoped.Async.Endpoints n Label SortName} {programs : Programs n Label Value}
    {trace : List (Event n Label Value)} {after : Configuration n Label Value}
    (projected : ∀ role, Scoped.Global.project role global = some (endpoints role))
    (typed : ∀ role, Typed (programs role) (endpoints role))
    (run : Run Configuration.step trace (Configuration.initial programs) after) :
    Scoped.Async.Traces global (trace.map Event.toGlobal) := by
  have initialized : Scoped.Async.ProjectsConfiguration (Scoped.Async.initial global)
      (Scoped.Async.Configuration.initial endpoints) :=
    ⟨fun role => Scoped.Global.project_async (projected role), Scoped.Async.initial_projects_queues global⟩
  exact (Scoped.Async.global_local_traces_iff initialized).mpr (local_traces_of_run typed run)

/-- The same finite process traces are admitted by the successfully compiled
CFSM network after erasing concrete payload values. -/
theorem compiled_traces_of_run [DecidableEq Label] [DecidableEq SortName]
    {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Scoped.Async.Endpoints n Label SortName} {programs : Programs n Label Value}
    {system : Cfsm.Network n (Label × List SortName)}
    {trace : List (Event n Label Value)} {after : Configuration n Label Value}
    (projected : ∀ role, Scoped.Global.projectFull role global = some (endpoints role))
    (compiled : ∀ role, Cfsm.compileLocal role (endpoints role) = .ok (system role))
    (typed : ∀ role, Typed (programs role) (endpoints role))
    (run : Run Configuration.step trace (Configuration.initial programs) after) :
    ∃ residual, Run Cfsm.Step (trace.map Event.erase) (Cfsm.initial system) residual := by
  have moved := (Scoped.Async.full_compiled_traces_iff projected compiled _).mp
    (global_traces_of_run projected typed run)
  simpa [List.map_map, Function.comp_def, Event.toGlobal] using moved

end Mpst.Process
