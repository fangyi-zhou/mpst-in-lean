import Mpst.Scoped.Async.Projection.HalfCompleteness
import Mpst.Scoped.Async.Projection.FullInitial
import Mpst.Scoped.Async.Association.Context.Embedding
import Mpst.Scoped.Projection.Plain
import Mpst.Theory.Cfsm.Correctness

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

omit [DecidableEq SortName] in
private theorem endpoint_compiled_traces_iff {endpoints : Endpoints n Label SortName}
    {system : Cfsm.Network n (Label × List SortName)}
    (compiled : ∀ role, Cfsm.compileLocal role (endpoints role) = .ok (system role))
    (trace : List (FifoEvent n Label SortName)) :
    Configuration.traces (Configuration.initial endpoints) trace ↔
      ∃ after, Run Cfsm.Step trace (Cfsm.initial system) after := by
  let bisimulations : Bisimulations system := fun role =>
    Classical.choose (Cfsm.compileLocal_bisimulation (compiled role))
  have related : Related bisimulations (Configuration.initial endpoints) (Cfsm.initial system) :=
    ⟨rfl, fun role => Classical.choose_spec (Cfsm.compileLocal_bisimulation (compiled role))⟩
  exact fifo_traces_iff related

/-- A closed protocol and its successfully projected and compiled endpoints
admit exactly the same finite prefixes of send and receive events. CFSM runs
start with empty, directed FIFO queues and impose no bound on queue size. -/
theorem compiled_traces_iff {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Endpoints n Label SortName} {system : Cfsm.Network n (Label × List SortName)}
    (projected : ∀ role, Global.project role global = some (endpoints role))
    (compiled : ∀ role, Cfsm.compileLocal role (endpoints role) = .ok (system role))
    (trace : List (Event (Fin n) Label SortName)) :
    Traces global trace ↔ ∃ after, Run Cfsm.Step (trace.map Event.toCfsm) (Cfsm.initial system) after := by
  have initialized : ProjectsConfiguration (initial global) (Configuration.initial endpoints) :=
    ⟨fun role => Global.project_async (projected role), initial_projects_queues global⟩
  exact (global_local_traces_iff initialized).trans (endpoint_compiled_traces_iff compiled _)

/-- Full half-meet projection and CFSM compilation preserve and reflect
every finite prefix of global asynchronous send and receive events. -/
theorem full_compiled_traces_iff {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Endpoints n Label SortName} {system : Cfsm.Network n (Label × List SortName)}
    (projected : ∀ role, Global.projectFull role global = some (endpoints role))
    (compiled : ∀ role, Cfsm.compileLocal role (endpoints role) = .ok (system role))
    (trace : List (Event (Fin n) Label SortName)) :
    Traces global trace ↔ ∃ after, Run Cfsm.Step (trace.map Event.toCfsm) (Cfsm.initial system) after :=
  (half_global_local_traces_iff (Global.projectFull_initial_configuration projected)).trans
    (endpoint_compiled_traces_iff compiled _)

/-- A network compiled from full projection produces traces admitted
by the journal global semantics. -/
theorem Association.full_compiled_traces {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Endpoints n Label SortName} {system : Cfsm.Network n (Label × List SortName)}
    (projected : ∀ role, Global.projectFull role global = some (endpoints role))
    (compiled : ∀ role, Cfsm.compileLocal role (endpoints role) = .ok (system role))
    {trace : List (Event (Fin n) Label SortName)}
    (walks : ∃ after, Run Cfsm.Step (trace.map Event.toCfsm) (Cfsm.initial system) after) :
    Association.Traces global trace :=
  Association.traces_of_existing ((full_compiled_traces_iff projected compiled trace).mpr walks)

end Mpst.Scoped.Async
