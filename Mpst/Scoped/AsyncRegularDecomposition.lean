import Mpst.Scoped.AsyncPruningProperties
import Mpst.Scoped.ReifyGraph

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

/-- The syntax-independent finite graph has the same observations as
its history-indexed tree. -/
theorem graph_bisimilar_unfolding (graph : Graph Role Label SortName) (state : graph.State) :
    Bisimilar graph.observe Tree.observes state (Tree.ofHeads graph.head state) := by
  let related (source : graph.State) (target : BranchTree) := target = Tree.ofHeads graph.head source
  refine ⟨related, rfl, ?_⟩
  rintro state tree agrees
  change tree = Tree.ofHeads graph.head state at agrees
  subst tree
  refine ⟨graph.head state, (graph.head state).map (Tree.ofHeads graph.head),
    rfl, Tree.head_ofHeads graph.head state, ?_, ?_⟩
  · exact (graph.head state).half_map (Tree.ofHeads graph.head) (fun _ => rfl)
  · exact (graph.head state).map_half (Tree.ofHeads graph.head) (fun _ => rfl)

theorem reify_bisimilar_unfolding (graph : Graph Role Label SortName) (state : graph.State) :
    Bisimilar observes Tree.observes (graph.reify state) (Tree.ofHeads graph.head state) :=
  (graph.reify_bisimilar state).trans graph.observe_functional (graph_bisimilar_unfolding graph state)

/-- A reified regular witness has exactly the paths of its unfolded tree. -/
theorem follows_reified_iff (graph : Graph Role Label SortName) (state : graph.State) (path : Path Act) :
    Follows observes (graph.reify state) path ↔ Follows Tree.observes (Tree.ofHeads graph.head state) path :=
  ⟨fun follows => follows.of_bisimilar observes_functional (reify_bisimilar_unfolding graph state),
    fun follows => follows.of_bisimilar Tree.observes_functional (reify_bisimilar_unfolding graph state).symm⟩

theorem Prunes.send_reified_sync {source : L} {graph : Graph Role Label SortName} {state : graph.State}
    (regular : Prunes .send observes source (Tree.ofHeads graph.head state)) :
    SyncSubtype (graph.reify state) source :=
  (reify_bisimilar_unfolding graph state).half.sync.trans Tree.observes_functional regular.send_sync

theorem Prunes.receive_reified_sync {source : L} {graph : Graph Role Label SortName} {state : graph.State}
    (regular : Prunes .receive observes source (Tree.ofHeads graph.head state)) :
    SyncSubtype source (graph.reify state) :=
  regular.receive_sync.trans Tree.observes_functional (reify_bisimilar_unfolding graph state).symm.half.sync

end Mpst.Scoped.Local.Async
