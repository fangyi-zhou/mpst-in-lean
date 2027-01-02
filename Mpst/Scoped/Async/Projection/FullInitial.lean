import Mpst.Scoped.Async.Projection.Half
import Mpst.Scoped.Graph.ControlRuntime
import Mpst.Scoped.Projection.Graph

namespace Mpst.Scoped.Async

open Mpst.Scoped.Control (Graph MenuMatches Node)
open Mpst.Scoped.Local (Alternative Head)

variable {n : Nat} {Label SortName StateType : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "R" => State (Fin n) Label SortName 0
local notation "CG" => Graph (Channel (Fin n)) Label SortName

private def RuntimeRelated {size : Nat} (view : Fin size → G) (related : StateType → Fin size → Prop)
    (runtime : R) (endpoint : StateType) : Prop :=
  ∃ state, SourceOf view runtime state ∧ related endpoint state

private theorem related_runtime_menu {size : Nat} {view : Fin size → G} {related : StateType → Fin size → Prop}
    {first : Alternative Label SortName (Fin size)} {rest : List (Alternative Label SortName (Fin size))}
    {label : Label} {sorts : List SortName} {next : R} {tail : Alternatives (Fin n) Label SortName 0}
    {direction : Direction} {other : Fin n} {head : Head (Fin n) Label SortName StateType}
    (paired : MenuMatches (SourceOf view) (first :: rest) (.cons label sorts next tail))
    (covers : Head.Half related head (.choice direction other first rest)) :
    Head.Half (fun endpoint runtime => RuntimeRelated view related runtime endpoint) head
      (.choice direction other ⟨label, sorts, next⟩ tail.alternatives) := by
  obtain ⟨forth, back⟩ := paired.same_offers
  have headMatched : Head.Half (fun state term => SourceOf view term state) (.choice direction other first rest)
      (.choice direction other ⟨label, sorts, next⟩ tail.alternatives) := by
    cases direction
    · exact .send back forth
    · exact .receive forth
  exact covers.trans headMatched (fun atControl atRuntime => ⟨_, atRuntime, atControl⟩)

private theorem compatible_ready_menu {graph : CG} {view : Fin graph.size → G}
    {related : StateType → Fin graph.size → Prop} {role : Fin n} {state : Fin graph.size} {global : R}
    {channel : Channel (Fin n)} {direction : Direction} {other : Fin n}
    {first : Alternative Label SortName (Fin graph.size)} {rest : List (Alternative Label SortName (Fin graph.size))}
    {unique : ((first :: rest).map Alternative.label).Nodup} {head : Head (Fin n) Label SortName StateType}
    (compiled : GraphViews graph view) (represented : SourceOf view global state)
    (node : graph.head state = .branch channel first rest unique) (visible : VisibleTo role (.ready channel) direction other)
    (covers : Head.Half related head (.choice direction other first rest)) :
    CompatibleHead role (RuntimeRelated view related) global head := by
  apply represented.of_view (fun term => CompatibleHead role (RuntimeRelated view related) term head)
    (fun _ hidden => .unfold hidden)
  obtain ⟨next, tail, exposed, paired⟩ := compiled.exposed_branch node
  rw [exposed]
  exact .visible visible (related_runtime_menu paired covers)

private theorem branch_of_reaches {graph : CG} {role : Fin n} {state : Fin graph.size}
    (reaches : graph.ReachesRole role state) :
    ∃ channel first rest unique, graph.head state = Node.branch channel first rest unique := by
  cases node : graph.head state with
  | «end» =>
    cases reaches with
    | here here => simp [node, Node.involves] at here
    | later offered _ => simp [node, Node.alternatives] at offered
  | branch channel first rest unique => exact ⟨channel, first, rest, unique, rfl⟩

private theorem frontier_compatible {graph : CG} {view : Fin graph.size → G}
    {related : StateType → Fin graph.size → Prop} {role : Fin n} {state : Fin graph.size}
    {menus : List (Head (Fin n) Label SortName (Fin graph.size))} {head : Head (Fin n) Label SortName StateType}
    (compiled : GraphViews graph view) (frontier : graph.ExposesFrontier role state menus)
    (covers : ∀ menu ∈ menus, Head.Half related head menu)
    {global : R} (represented : SourceOf view global state) :
    CompatibleHead role (RuntimeRelated view related) global head := by
  induction frontier generalizing global with
  | absent off =>
    have atEnd := covers .end List.mem_cons_self
    cases atEnd
    exact .absent (fun occurs => off (represented.reaches compiled occurs))
  | sender node actor =>
    exact compatible_ready_menu compiled represented node (.readySend actor) (covers _ List.mem_cons_self)
  | receiver node actor =>
    exact compatible_ready_menu compiled represented node (.readyReceive actor) (covers _ List.mem_cons_self)
  | @hidden state invisible reachable resume children ih =>
    obtain ⟨channel, first, rest, _, node⟩ := branch_of_reaches reachable
    obtain ⟨next, tail, exposed, paired⟩ := compiled.exposed_branch node
    have notSender : role ≠ channel.sender := by
      intro same
      apply invisible
      rw [node]
      exact .inl same
    have notReceiver : role ≠ channel.receiver := by
      intro same
      apply invisible
      rw [node]
      exact .inr same
    apply represented.of_view (fun term => CompatibleHead role (RuntimeRelated view related) term head)
      (fun _ hidden => .unfold hidden)
    rw [exposed]
    apply CompatibleHead.readyHidden notSender notReceiver
    intro label sorts branch index position
    obtain ⟨target, present, corresponds⟩ := MenuMatches.chosen_at paired position
    have available : (⟨label, sorts, target⟩ : Alternative Label SortName (Fin graph.size)) ∈
        (graph.head state).alternatives := by
      rw [node]
      exact present
    let entry : {alt : Alternative Label SortName (Fin graph.size) // alt ∈ (graph.head state).alternatives} :=
      ⟨⟨label, sorts, target⟩, available⟩
    apply ih entry _ corresponds
    intro menu offered
    exact covers menu (List.mem_flatMap.mpr ⟨entry, List.mem_attach _ entry, offered⟩)

/-- A successful full graph projection yields runtime compatibility at the
initial asynchronous state. -/
theorem fullGraph_initial_compatible [DecidableEq Label] [DecidableEq SortName]
    {protocol : G} {graph : CG} {role : Fin n} {endpoint : Local.Graph (Fin n) Label SortName}
    (compiled : Control.compile protocol = .ok graph) (projected : graph.projectFull role = some endpoint) :
    Compatible endpoint.observe role (initial protocol) endpoint.start := by
  obtain ⟨view, exposes, compiled⟩ := Control.compile_respects_heads compiled
  obtain ⟨_, related, root, candidate⟩ := Control.Graph.projectFull_menu_candidate projected
  refine Compatible.coinduct endpoint.observe role (RuntimeRelated view related) ?_
    (initial protocol) endpoint.start ⟨graph.start, ⟨protocol, exposes, rfl⟩, root⟩
  rintro global endpointState ⟨state, corresponds, related⟩
  obtain ⟨head, observed, unique, covers⟩ := candidate.exposes related
  obtain ⟨menus, computed⟩ := Option.isSome_iff_exists.mp
    ((graph.frontiers_isSome_iff role).mpr (candidate.ready related))
  have exposed := graph.frontiers_sound role computed
  exact ⟨head, observed, unique, frontier_compatible compiled exposed (covers exposed) corresponds⟩

end Mpst.Scoped.Async

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

/-- An executable full projection initially satisfies the asynchronous
runtime relation, with both the local menu and residual targets retained. -/
theorem projectFull_async {role : Fin n} {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoint : Scoped.Local (Fin n) Label SortName 0} (success : projectFull role global = some endpoint) :
    Async.HalfProjects role (Async.initial global) endpoint := by
  cases compiled : Control.compile global with
  | error => simp only [projectFull, compiled] at success; cases success
  | ok graph =>
    cases projected : graph.projectFull role with
    | none => simp only [projectFull, compiled, projected] at success; cases success
    | some localGraph =>
      have same : localGraph.reify localGraph.start = endpoint := by
        apply Option.some.inj
        simpa only [projectFull, compiled, projected] using success
      subst endpoint
      have compatible := Async.fullGraph_initial_compatible compiled projected
      obtain ⟨related, start, heads⟩ := localGraph.reify_respects_heads localGraph.start
      apply Async.Compatible.of_representation (represented := fun state type => related type state)
        localGraph.observe_functional _ compatible start
      intro state type associated
      obtain ⟨resume, visible, successors⟩ := heads associated
      exact ⟨resume, localGraph.head state, rfl, visible, successors⟩

theorem projectFull_initial_configuration {global : Scoped.Global (Fin n) Label SortName 0}
    {endpoints : Async.Endpoints n Label SortName}
    (projected : ∀ role, projectFull role global = some (endpoints role)) :
    Async.HalfProjectsConfiguration (Async.initial global) (Async.Configuration.initial endpoints) :=
  ⟨fun role => projectFull_async (projected role), Async.initial_projects_queues global⟩

end Mpst.Scoped.Global
