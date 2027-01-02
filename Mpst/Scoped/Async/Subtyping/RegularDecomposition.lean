import Mpst.Scoped.Async.Pruning.Properties
import Mpst.Scoped.Async.Subtyping.RegularGraft
import Mpst.Scoped.Graph.ReifyGraph
import Mpst.Scoped.Pruning.CompiledPruning
import Mpst.Scoped.Async.Pruning.Schedule

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}
local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "L" => Local Role Label SortName 0

/-- A bisimulation preserves every finite or infinite maximal path. -/
theorem Follows.of_bisimilar {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} {path : Path Act} (observes : left.Functional)
    (bisimilar : Bisimilar left right a b) (follows : Follows left a path) :
    Follows right b path := by
  obtain ⟨corresponds, start, heads⟩ := bisimilar
  let related := fun b path => ∃ a, corresponds a b ∧ Follows left a path
  apply Follows.coinduct right related ?_ b path ⟨a, start, follows⟩
  rintro b path ⟨a, matched, follows⟩
  obtain ⟨first, last, atFirst, atLast, _, covers⟩ := heads matched
  have continuation :
      (path.atIndex 0 = none ∧ left a .end) ∨
        ∃ (action : Act) (next : A), path.atIndex 0 = some action ∧
          ObservedStep left action.direction action.peer action.label action.sorts a next ∧
          Follows left next path.tail := Follows.eq_1 _ _ _ ▸ follows
  rcases continuation with ⟨ended, atEnd⟩ | ⟨action, next, step, advance, remaining⟩
  · obtain rfl := observes atFirst atEnd
    cases covers
    exact .inl ⟨ended, atLast⟩
  · obtain ⟨_, atStep, moves⟩ := advance
    obtain rfl := observes atFirst atStep
    obtain ⟨after, moved, keeps⟩ := covers.cover_step moves
    exact .inr ⟨action, after, step, ⟨_, atLast, moved⟩, next, keeps, remaining⟩

/-- A total head coalgebra has the same observations as its unfolded tree. -/
theorem Tree.ofHeads_bisimilar (heads : A → Head Role Label SortName A) (state : A) :
    Bisimilar (fun source visible => heads source = visible) Tree.observes state (Tree.ofHeads heads state) := by
  let related (source : A) (target : BranchTree) := target = Tree.ofHeads heads source
  refine ⟨related, rfl, ?_⟩
  rintro state tree agrees
  change tree = Tree.ofHeads heads state at agrees
  subst tree
  refine ⟨heads state, (heads state).map (Tree.ofHeads heads),
    rfl, Tree.head_ofHeads heads state, ?_, ?_⟩
  · exact (heads state).half_map (Tree.ofHeads heads) (fun _ => rfl)
  · exact (heads state).map_half (Tree.ofHeads heads) (fun _ => rfl)

theorem graph_bisimilar_unfolding (graph : Graph Role Label SortName) (state : graph.State) :
    Bisimilar graph.observe Tree.observes state (Tree.ofHeads graph.head state) :=
  Tree.ofHeads_bisimilar graph.head state

theorem reify_bisimilar_unfolding (graph : Graph Role Label SortName) (state : graph.State) :
    Bisimilar observes Tree.observes (graph.reify state) (Tree.ofHeads graph.head state) :=
  (graph.reify_bisimilar state).trans graph.observe_functional (graph_bisimilar_unfolding graph state)

/-- A reified regular witness has exactly the paths of its unfolded tree. -/
theorem follows_reified_iff (graph : Graph Role Label SortName) (state : graph.State) (path : Path Act) :
    Follows observes (graph.reify state) path ↔ Follows Tree.observes (Tree.ofHeads graph.head state) path :=
  ⟨fun follows => follows.of_bisimilar observes_functional (reify_bisimilar_unfolding graph state),
    fun follows => follows.of_bisimilar Tree.observes_functional (reify_bisimilar_unfolding graph state).symm⟩

/-- Reification preserves input and output prunings, including the order
of every retained menu. -/
theorem reify_prunes_iff (graph : Graph Role Label SortName) (state : graph.State)
    (resolve : Direction) (tree : BranchTree) :
    Prunes resolve observes (graph.reify state) tree ↔ Prunes resolve graph.observe state tree := by
  obtain ⟨linked, root, observesLinked⟩ := graph.reify_respects_heads state
  have heads {type current} (related : linked type current) :
      ∃ localHead graphHead, observes type localHead ∧ graph.observe current graphHead ∧
        Pruning.HeadMatch linked localHead graphHead := by
    obtain ⟨resume, exposed, next⟩ := observesLinked related
    refine ⟨_, graph.head current, exposed, rfl, ?_⟩
    cases graph.head current with
    | «end» => exact .end
    | choice direction peer alt rest =>
      exact .choice (Pruning.Menu.map_children (fun alt => resume alt.next) (alt :: rest)
        (fun alt _ => next alt.next)).symm
  constructor
  · exact fun pruned => pruned.of_matching_heads observes_functional heads root
  · intro pruned
    apply pruned.of_matching_heads graph.observe_functional (linked := fun current type => linked type current) ?_ root
    intro current type related
    obtain ⟨localHead, graphHead, exposed, visible, aligned⟩ := heads related
    exact ⟨graphHead, localHead, visible, exposed, aligned.symm⟩

private theorem Tree.normalize_bisimilar (tree : BranchTree) :
    Bisimilar Tree.observes Tree.observes tree tree.normalize := by
  let linked (before after : BranchTree) := after = before.normalize
  refine ⟨linked, rfl, ?_⟩
  rintro before _ ⟨⟩
  exact ⟨before.head, before.head.map Tree.normalize, rfl, before.head_normalize,
    before.head.half_map Tree.normalize (fun _ => rfl), before.head.map_half Tree.normalize (fun _ => rfl)⟩

/-- Normalizing a tree preserves all of its maximal paths. -/
theorem Tree.follows_normalize_iff (tree : BranchTree) (path : Path Act) :
    Follows Tree.observes tree.normalize path ↔ Follows Tree.observes tree path :=
  ⟨fun walks => walks.of_bisimilar Tree.observes_functional (tree.normalize_bisimilar).symm,
    fun walks => walks.of_bisimilar Tree.observes_functional tree.normalize_bisimilar⟩

/-- Normalization keeps the ordered menus and the original pruning choices. -/
theorem Prunes.normalize {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree : BranchTree} (pruned : Prunes resolve source state tree) :
    Prunes resolve source state tree.normalize := by
  let linked state tree := ∃ original, Prunes resolve source state original ∧ tree = original.normalize
  apply Prunes.coinduct resolve source linked ?_ state tree.normalize ⟨tree, pruned, rfl⟩
  rintro state _ ⟨original, prior, rfl⟩
  obtain ⟨visible, observed, selection⟩ := prior.heads
  refine ⟨visible, observed, ?_⟩
  rw [Tree.head_normalize]
  exact selection.map_right Tree.normalize (fun next => ⟨_, next, rfl⟩)

theorem Prunes.send_reified_sync {source : L} {graph : Graph Role Label SortName} {state : graph.State}
    (regular : Prunes .send observes source (Tree.ofHeads graph.head state)) :
    SyncSubtype (graph.reify state) source :=
  (reify_bisimilar_unfolding graph state).half.sync.trans Tree.observes_functional regular.send_sync

theorem Prunes.receive_reified_sync {source : L} {graph : Graph Role Label SortName} {state : graph.State}
    (regular : Prunes .receive observes source (Tree.ofHeads graph.head state)) :
    SyncSubtype source (graph.reify state) :=
  regular.receive_sync.trans Tree.observes_functional (reify_bisimilar_unfolding graph state).symm.half.sync

end Mpst.Scoped.Local.Async
