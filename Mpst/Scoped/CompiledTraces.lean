import Mpst.Scoped.AsyncCompleteness
import Mpst.Scoped.Projection
import Mpst.Theory.CompileCfsm

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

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
  let bisimulations : Bisimulations system := fun role =>
    Classical.choose (Cfsm.compileLocal_bisimulation (compiled role))
  have related : Related bisimulations (Configuration.initial endpoints) (Cfsm.initial system) :=
    ⟨rfl, fun role => Classical.choose_spec (Cfsm.compileLocal_bisimulation (compiled role))⟩
  exact (global_local_traces_iff initialized).trans (fifo_traces_iff related)

end Mpst.Scoped.Async
