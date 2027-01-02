import Mpst.Scoped.Async.Association.Liveness.HeadProgress
import Mpst.Scoped.Async.Association.Definition
import Mpst.Scoped.Merge.CoinductiveGraphMerge
import Mpst.Scoped.Graph.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (Graph MenuMatches Node)
open Local (Alternative Head)
open Local.Async (Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "R" => State (Fin n) Label SortName 0
local notation "CG" => Graph (Channel (Fin n)) Label SortName
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem map_menu {A B : Type} {rel : R → A → Prop} {mapped : R → B → Prop}
    {alts : List (Alternative Label SortName A)} {branches : Alternatives (Fin n) Label SortName 0}
    (paired : MenuMatches rel alts branches) (f : A → B)
    (each : ∀ alt ∈ alts, ∀ {term}, rel term alt.next → mapped term (f alt.next)) :
    MenuMatches mapped (alts.map (Alternative.map f)) branches := by
  induction paired with
  | nil => exact .nil
  | cons related _ ih =>
    exact .cons (each _ List.mem_cons_self related)
      (ih (fun alt present => each alt (List.mem_cons_of_mem _ present)))

private def Computed (graph : CG) (view : Fin graph.size → G) (role : Fin n)
    (runtime : R) (queue : Q) (endpoint : T) : Prop :=
  queue = [] ∧ ∃ state, SourceOf view runtime state ∧ (graph.projectAt role state).isSome ∧
    endpoint = graph.projectionTree role state

private theorem computed_children {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    {alts : List (Alternative Label SortName (Fin graph.size))} {branches : Alternatives (Fin n) Label SortName 0}
    (paired : MenuMatches (SourceOf view) alts branches)
    (computed : ∀ alt ∈ alts, (graph.projectAt role alt.next).isSome) :
    MenuMatches (fun next endpoint => Computed graph view role next [] endpoint)
      (alts.map (Alternative.map (graph.projectionTree role))) branches :=
  map_menu paired _ (fun alt present _ related => ⟨rfl, _, related, computed alt present, rfl⟩)

private theorem compiled_visible {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    {state : Fin graph.size} {endpoint : Local.Graph (Fin n) Label SortName}
    {channel : Channel (Fin n)} {direction : Direction} {peer : Fin n}
    {first : Alternative Label SortName (Fin graph.size)} {rest : List (Alternative Label SortName (Fin graph.size))}
    {label : Label} {sorts : List SortName} {next : R} {tail : Alternatives (Fin n) Label SortName 0}
    (projected : graph.projectAt role state = some endpoint)
    (participant : VisibleTo role (.ready channel) direction peer)
    (frontier : graph.ExposesFrontier role state [.choice direction peer first rest])
    (paired : MenuMatches (SourceOf view) (first :: rest) (.cons label sorts next tail)) :
    ProjectionHead Tree.observes role (Computed graph view role)
      (.branch (.ready channel) label sorts next tail) [] (graph.projectionTree role state) := by
  have children : ∀ alt ∈ first :: rest, (graph.projectAt role alt.next).isSome :=
    fun alt offered => Control.Graph.projectAt_frontier_child projected frontier List.mem_cons_self offered
  exact .readyActive participant (Control.Graph.projectionTree_singleton_frontier frontier)
    (.refl _) (computed_children paired children)

private theorem compiled_hidden {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    {state : Fin graph.size} {endpoint : Local.Graph (Fin n) Label SortName}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
    {next : R} {tail : Alternatives (Fin n) Label SortName 0}
    {first : Alternative Label SortName (Fin graph.size)} {rest : List (Alternative Label SortName (Fin graph.size))}
    {unique : ((first :: rest).map Alternative.label).Nodup}
    (projected : graph.projectAt role state = some endpoint)
    (node : graph.head state = .branch channel first rest unique)
    (notSender : role ≠ channel.sender) (notReceiver : role ≠ channel.receiver)
    (paired : MenuMatches (SourceOf view) (first :: rest) (.cons label sorts next tail)) :
    ProjectionHead Tree.observes role (Computed graph view role)
      (.branch (.ready channel) label sorts next tail) [] (graph.projectionTree role state) := by
  have hidden : ¬ (graph.head state).involves role := by
    rw [node]
    exact fun involved => involved.elim notSender notReceiver
  have nonempty : (graph.head state).alternatives ≠ [] := by simp [node, Node.alternatives]
  obtain ⟨components, projects, merged⟩ := Control.Graph.projectAt_hidden_fullMerge projected hidden nonempty
  have rewriteComponent (alt : {entry // entry ∈ (graph.head state).alternatives}) :
      Tree.ofHeads (components alt).head (components alt).start = graph.projectionTree role alt.val.next :=
    (Control.Graph.projectionTree_eq_unfolding (projects alt)).symm
  have operands : ((graph.head state).alternatives.attach.map fun alt =>
      Tree.ofHeads (components alt).head (components alt).start) =
      (first :: rest).map fun alt => graph.projectionTree role alt.next := by
    let edges := (graph.head state).alternatives
    calc
      _ = edges.attach.map (fun alt => graph.projectionTree role alt.val.next) := by
        apply List.map_congr_left
        exact fun alt _ => rewriteComponent alt
      _ = edges.map (fun alt => graph.projectionTree role alt.next) :=
        List.attach_map_val (l := edges) (f := fun alt => graph.projectionTree role alt.next)
      _ = _ := by rw [show edges = first :: rest by simp [edges, node, Node.alternatives]]
  rw [operands, ← Control.Graph.projectionTree_eq_unfolding projected] at merged
  have children : ∀ alt ∈ first :: rest, (graph.projectAt role alt.next).isSome := by
    intro alt offered
    have present : alt ∈ (graph.head state).alternatives := by rw [node]; exact offered
    exact Option.isSome_iff_exists.mpr ⟨_, projects ⟨alt, present⟩⟩
  apply ProjectionHead.readyHidden notSender notReceiver (computed_children paired children)
  simpa only [List.map_map, Function.comp_def, Alternative.map] using merged

/-- A successful graph projection has the journal's exact endpoint and
empty-queue projection at the initial source protocol. -/
theorem fullGraph_initial_projects {protocol : G} {graph : CG}
    {role : Fin n} {endpoint : Local.Graph (Fin n) Label SortName}
    (compiled : Control.compile protocol = .ok graph) (projected : graph.projectFull role = some endpoint) :
    Projects Tree.observes role (initial protocol) [] (Tree.ofHeads endpoint.head endpoint.start) := by
  obtain ⟨view, exposed, views⟩ := Control.compile_respects_heads compiled
  rw [← Control.Graph.projectionTree_eq_unfolding projected]
  apply Projects.coinduct Tree.observes role (Computed graph view role) ?_ _ _ _
    ⟨rfl, graph.start, ⟨protocol, exposed, rfl⟩, Option.isSome_iff_exists.mpr ⟨_, projected⟩, rfl⟩
  rintro runtime queue type ⟨rfl, state, represented, computed, rfl⟩
  obtain ⟨localGraph, built⟩ := Option.isSome_iff_exists.mp computed
  refine ⟨?_, fun _ => rfl, initial (view state), ?_, ?_⟩
  · intro inactive
    have off : ¬ graph.ReachesRole role state := by
      intro reaches
      exact Bool.noConfusion (inactive.symm.trans (hasActingParticipant_of_participates
        (represented.participates views reaches)))
    exact Control.Graph.projectionTree_singleton_frontier (.absent off)
  · obtain ⟨source, visible, rfl⟩ := represented
    exact initial_exposes visible
  · cases node : graph.head state with
    | «end» =>
      have viewEnd : view state = .end := by
        have matched := views state
        rw [node] at matched
        generalize view state = head at matched ⊢
        cases matched
        rfl
      have off : ¬ graph.ReachesRole role state := by
        intro reaches
        cases reaches with
        | here part => simp [node, Node.involves] at part
        | later offered _ => simp [node, Node.alternatives] at offered
      rw [viewEnd]
      exact .end (Control.Graph.projectionTree_singleton_frontier (.absent off))
    | branch channel first rest unique =>
      obtain ⟨next, tail, viewBranch, matched⟩ := GraphViews.exposed_branch views node
      rw [viewBranch]
      change ProjectionHead Tree.observes role (Computed graph view role)
        (.branch (.ready channel) first.label first.sorts (initial next) (initialAlternatives tail)) []
        (graph.projectionTree role state)
      by_cases sends : role = channel.sender
      · exact compiled_visible built (.readySend sends) (.sender node sends) matched
      · by_cases receives : role = channel.receiver
        · exact compiled_visible built (.readyReceive receives) (.receiver node receives) matched
        · exact compiled_hidden built node sends receives matched

end Mpst.Scoped.Async.Association

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

/-- The executable source projection returns scoped syntax bisimilar to
a journal projection of the same source, with an empty initial queue. -/
theorem projectFull_initial_projects {role : Fin n} {protocol : Scoped.Global (Fin n) Label SortName 0}
    {endpoint : Scoped.Local (Fin n) Label SortName 0} (success : projectFull role protocol = some endpoint) :
    ∃ (tree : Local.Async.Tree (Fin n) Label SortName),
      Async.Association.Projects Local.Async.Tree.observes role (Async.initial protocol) [] tree ∧
      Local.Bisimilar Local.observes Local.Async.Tree.observes endpoint tree := by
  cases compiled : Control.compile protocol with
  | error => simp only [projectFull, compiled] at success; cases success
  | ok graph =>
    cases projected : graph.projectFull role with
    | none => simp only [projectFull, compiled, projected] at success; cases success
    | some localGraph =>
      have same : localGraph.reify localGraph.start = endpoint := by
        apply Option.some.inj
        simpa only [projectFull, compiled, projected] using success
      subst endpoint
      exact ⟨_, Async.Association.fullGraph_initial_projects compiled projected,
        Local.Async.reify_bisimilar_unfolding localGraph localGraph.start⟩

end Mpst.Scoped.Global

namespace Mpst.Scoped.Async.Association

open Local.Async (AsyncSubSubsort Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

/-- The typing context assembled from a complete set of successful source
projections satisfies association from empty queues. Any retained role
outside the protocol is already at termination. -/
theorem associated_initial_projections {subsort : SortName → SortName → Prop}
    (reflexive : ∀ sort, subsort sort sort)
    {protocol : Scoped.Global (Fin n) Label SortName 0} {endpoints : Endpoints n Label SortName}
    (projected : ∀ role, Global.projectFull role protocol = some (endpoints role)) :
    AssociatedContext subsort Local.observes Tree.observes (initial protocol)
      (fun role => some ([], endpoints role)) := by
  constructor
  · intro role _
    obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
    exact ⟨([], endpoints role), [], tree, rfl, projection, SenderQueueSubtype.refl subsort reflexive [],
      AsyncSubSubsort.of_existing subsort reflexive
        (same.half.sync.async Local.observes_functional Tree.observes_functional)⟩
  · intro role inactive entry present
    cases Option.some.inj present
    obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
    have ended := projection.heads.1 (initial_roles_act role protocol ▸ inactive)
    obtain ⟨first, last, left, right, half⟩ := same.half.heads
    rw [Tree.observes_functional right ended] at half
    cases half
    exact ⟨rfl, left⟩

/-- Successful executable projections supply the structural association
at the initial cut. -/
theorem structurallyAssociated_initial_projections {subsort : SortName → SortName → Prop}
    (reflexive : ∀ sort, subsort sort sort)
    {protocol : Scoped.Global (Fin n) Label SortName 0} {endpoints : Endpoints n Label SortName}
    (projected : ∀ role, Global.projectFull role protocol = some (endpoints role)) :
    StructurallyAssociated (subsort := subsort) (observe := Local.observes) (initial protocol)
      (fun role => some ([], endpoints role)) := by
  intro role _
  obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (projected role)
  exact ⟨endpoints role, [], tree, rfl, projection, Local.Async.SyncSubSubsort.of_sync subsort reflexive same.half.sync⟩

end Mpst.Scoped.Async.Association
