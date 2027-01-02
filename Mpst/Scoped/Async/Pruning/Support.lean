import Mpst.Scoped.Async.Pruning.Monitor
import Mpst.Scoped.Async.Subtyping.RegularDecomposition
import Mpst.Scoped.Async.Subtyping.RegularRefutation

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "K" => Direction × Role
local notation "A" => Action Role Label SortName
local notation "T" => Tree Role Label SortName
local notation "Linear" => Path A

private def key (action : A) : K := (action.direction, action.peer)

private def subsequences {Key : Type} : List Key → List (List Key)
  | [] => [[]]
  | first :: rest => subsequences rest ++ (subsequences rest).map (first :: ·)

private theorem filter_mem_subsequences {Key : Type} (keys : List Key) (select : Key → Bool) :
    keys.filter select ∈ subsequences keys := by
  induction keys with
  | nil => exact List.mem_cons_self
  | cons first rest ih =>
    rw [subsequences, List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

private theorem subsequence_sublist {Key : Type} {keys recorded : List Key}
    (present : recorded ∈ subsequences keys) : recorded.Sublist keys := by
  induction keys generalizing recorded with
  | nil =>
    obtain rfl := List.mem_singleton.mp present
    exact .slnil
  | cons first rest ih =>
    rw [subsequences] at present
    rcases List.mem_append.mp present with earlier | later
    · exact .cons first (ih earlier)
    · obtain ⟨_, member, rfl⟩ := List.mem_map.mp later
      exact .cons_cons first (ih member)

private abbrev Recorded (keys : List K) := {seen : List K // seen ∈ subsequences keys}

private def emptyRecorded (keys : List K) : Recorded keys :=
  ⟨[], by
    induction keys with
    | nil => exact List.mem_cons_self
    | cons first rest ih => exact List.mem_append_left _ ih⟩

/-- Record the keys seen so far and require some original path to contain
all of them. The witness can depend on the keys of the current branch. -/
private abbrev supportMonitor [DecidableEq Role] (keys : List K) (original : T) : SafetyMonitor Role where
  State := Recorded keys
  states := (subsequences keys).attach
  allStates := List.mem_attach _
  stateEq := inferInstance
  allowed seen := ∃ path, Follows Tree.observes original path ∧
    ∀ actionKey ∈ seen.val, path.Occurs (fun action => key action = actionKey)
  advance seen direction peer :=
    ⟨keys.filter (fun actionKey => decide (actionKey ∈ seen.val ∨ actionKey = (direction, peer))),
      filter_mem_subsequences keys _⟩

private theorem mem_advanced [DecidableEq Role] {keys : List K} {original : T} {seen : Recorded keys}
    {direction : Direction} {peer : Role} {actionKey : K} :
    actionKey ∈ ((supportMonitor keys original).advance seen direction peer).val ↔
      actionKey ∈ keys ∧ (actionKey ∈ seen.val ∨ actionKey = (direction, peer)) := by
  simp

private theorem mem_recorded_iff [DecidableEq Role] {keys : List K} {original : T} {actionKey : K}
    (available : actionKey ∈ keys) (depth : Nat) (seen : Recorded keys) (path : Linear) :
    actionKey ∈ (path.runMonitor (supportMonitor keys original) depth seen).val ↔
      actionKey ∈ seen.val ∨ ∃ index < depth, ∃ action, path.atIndex index = some action ∧ key action = actionKey := by
  induction depth generalizing seen path with
  | zero => simp [Path.runMonitor]
  | succ depth ih =>
    cases head : path.atIndex 0 with
    | none =>
      have stopped := Path.eq_end head
      subst path
      simp [Path.runMonitor, Path.end]
    | some action =>
      simp only [Path.runMonitor, head]
      rw [ih, mem_advanced (original := original), and_iff_right available]
      constructor
      · rintro ((wasSeen | now) | ⟨index, before, step, present, onKey⟩)
        · exact .inl wasSeen
        · exact .inr ⟨0, Nat.zero_lt_succ _, action, head, now.symm⟩
        · exact .inr ⟨index + 1, Nat.succ_lt_succ before, step, present, onKey⟩
      · rintro (wasSeen | ⟨index, before, step, present, onKey⟩)
        · exact .inl (.inl wasSeen)
        · cases index with
          | zero =>
            obtain rfl := Option.some.inj (head.symm.trans present)
            exact .inl (.inr onKey.symm)
          | succ index => exact .inr ⟨index, Nat.lt_of_succ_lt_succ before, step, present, onKey⟩

private def graphKeys (graph : Graph Role Label SortName) : List K :=
  graph.states.filterMap fun state => match graph.head state with
    | .end => none
    | .choice direction peer _ _ => some (direction, peer)

private theorem graph_path_key_mem {graph : Graph Role Label SortName} {state : graph.State} {path : Linear}
    (follows : Follows graph.observe state path) {index : Nat} {action : A}
    (selected : path.atIndex index = some action) : key action ∈ graphKeys graph := by
  induction index generalizing path state with
  | zero =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨first, _, head, move, _⟩
    · rw [ended] at selected
      cases selected
    · obtain rfl := Option.some.inj (selected.symm.trans head)
      obtain ⟨_, visible, step⟩ := move
      cases step
      refine List.mem_filterMap.mpr ⟨state, graph.allStates state, ?_⟩
      simpa [Graph.observe, key] using congrArg (fun hd => match hd with
        | .end => none
        | .choice direction peer _ _ => some (direction, peer)) visible
  | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨_, _, _, _, rest⟩
    · rw [Path.eq_end ended] at selected
      cases selected
    · exact ih rest selected

private theorem exists_key_prefix (keys : List K) (path : Linear) :
    ∃ depth, ∀ actionKey ∈ keys, path.Occurs (fun action => key action = actionKey) →
      ∃ index < depth, ∃ action, path.atIndex index = some action ∧ key action = actionKey := by
  classical
  induction keys with
  | nil => exact ⟨0, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | cons first rest ih =>
    obtain ⟨bound, later⟩ := ih
    by_cases occurs : path.Occurs (fun action => key action = first)
    · obtain ⟨index, action, visible, exactKey⟩ := occurs
      refine ⟨max (index + 1) bound, ?_⟩
      intro actionKey present witnessed
      rcases List.mem_cons.mp present with rfl | amongRest
      · exact ⟨index, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _), action, visible, exactKey⟩
      · obtain ⟨i, early, other, step, exactKey⟩ := later actionKey amongRest witnessed
        exact ⟨i, Nat.lt_of_lt_of_le early (Nat.le_max_right _ _), other, step, exactKey⟩
    · refine ⟨bound, ?_⟩
      intro actionKey present witnessed
      rcases List.mem_cons.mp present with rfl | amongRest
      · exact (occurs witnessed).elim
      · exact later actionKey amongRest witnessed

/-- Regularization need not add any new combinations of action keys.
Every maximal path of the regular pruning has its keys covered by some
maximal path of the original pruning. Different paths may use different
witnesses. -/
theorem exists_regular_pruning_preserving_action_sets [DecidableEq Role] (graph : Graph Role Label SortName)
    (state : graph.State) (resolve : Direction) (wellFormed : graph.WellFormed)
    {tree : T} (pruned : Prunes resolve graph.observe state tree) :
    ∃ (regular : Graph Role Label SortName) (root : regular.State),
      regular.WellFormed ∧ Prunes resolve graph.observe state (Tree.ofHeads regular.head root) ∧
      ∀ path, Follows Tree.observes (Tree.ofHeads regular.head root) path →
        ∃ witness, Follows Tree.observes tree witness ∧ path.ActionSubset witness := by
  let keys := graphKeys graph
  let monitor := supportMonitor keys tree
  let start := emptyRecorded keys
  have safe : tree.Satisfies monitor start := by
    apply (Tree.satisfies_iff_paths monitor start tree).mpr
    intro path follows depth
    refine ⟨path, follows, ?_⟩
    intro actionKey recorded
    have available : actionKey ∈ keys := (subsequence_sublist (path.runMonitor monitor depth start).property).subset recorded
    rcases (mem_recorded_iff available depth start path).mp recorded with before | ⟨index, _, action, seen, same⟩
    · exact (List.not_mem_nil before).elim
    · exact ⟨index, action, seen, same⟩
  obtain ⟨regular, root, form, stillPruned, monitors⟩ :=
    exists_regular_pruning_satisfying_monitor graph monitor state start resolve wellFormed ⟨tree, pruned, safe⟩
  refine ⟨regular, root, form, stillPruned, ?_⟩
  intro path follows
  obtain ⟨depth, through⟩ := exists_key_prefix keys path
  obtain ⟨witness, chosen, covered⟩ :=
    (Tree.satisfies_iff_paths monitor start (Tree.ofHeads regular.head root)).mp monitors path follows depth
  refine ⟨witness, chosen, ?_⟩
  intro direction peer seen
  have occurs : path.Occurs (fun a => key a = (direction, peer)) := by simpa [key] using seen
  obtain ⟨index, action, selected, atKey⟩ := occurs
  have available : (direction, peer) ∈ keys := atKey ▸ graph_path_key_mem (stillPruned.source_path follows) selected
  have recorded := (mem_recorded_iff (original := tree) available depth start path).mpr (.inr (through _ available ⟨index, action, selected, atKey⟩))
  simpa [key] using covered (direction, peer) recorded

/-- Keep the ordered menus through a finite cut and bound the action-key
set of each regular suffix by the keys of a corresponding original suffix. -/
theorem exists_regular_pruning_preserving_suffix_action_sets [DecidableEq Role]
    (graph : Graph Role Label SortName) (state : graph.State) (resolve : Direction)
    (wellFormed : graph.WellFormed) (depth : Nat) {tree : T}
    (pruned : Prunes resolve graph.observe state tree) :
    ∃ (regular : Graph Role Label SortName) (root : regular.State),
      regular.WellFormed ∧ Prunes resolve graph.observe state (Tree.ofHeads regular.head root) ∧
      ∀ path, Follows Tree.observes (Tree.ofHeads regular.head root) path →
        ∃ witness, Follows Tree.observes tree witness ∧ Path.Restricts depth witness path := by
  let related (new original : T) := ∀ path, Follows Tree.observes new path →
    ∃ witness, Follows Tree.observes original witness ∧ path.ActionSubset witness
  have unrestricted (depth : Nat) (tree : T) : tree.ForallAtCut (fun _ => True) depth := by
    induction depth generalizing tree with
    | zero => trivial
    | succ depth ih => exact fun alt _ => ih alt.next
  have realizeCut {current : graph.State} {original : T}
      (given : Prunes resolve graph.observe current original) (_ : True) :
      ∃ after, Prunes resolve graph.observe current after ∧
        after.HasRegularPresentation ∧ related after original := by
    obtain ⟨regular, root, form, stillPruned, compares⟩ :=
      exists_regular_pruning_preserving_action_sets graph current resolve wellFormed given
    exact ⟨_, stillPruned, ⟨regular, root, form, rfl⟩, compares⟩
  obtain ⟨regular, root, form, stillPruned, matching⟩ :=
    exists_regular_pruning_matching_cut_with graph state resolve wellFormed depth
      realizeCut pruned (unrestricted depth tree)
  exact ⟨regular, root, form, stillPruned,
    fun _ follows => matching.restricts_paths (unrestricted depth tree) (fun relation _ => relation) follows⟩

/-- A uniform cut on the output pruning suffices for a finite-state
output witness against a fixed input pruning. The input pruning can
remain arbitrary. -/
theorem exists_regular_output_refutation_of_cut_restrictions [DecidableEq Role]
    (graph : Graph Role Label SortName) (state : graph.State) (wellFormed : graph.WellFormed)
    (depth : Nat) {output input : T} (pruned : Prunes .send graph.observe state output)
    (rejects : ∀ reference candidate tested,
      Follows Tree.observes output reference → Path.Restricts depth reference candidate →
      Follows Tree.observes input tested → ¬ Refines candidate tested) :
    ∃ (regular : Graph Role Label SortName) (root : regular.State),
      regular.WellFormed ∧ Prunes .send graph.observe state (Tree.ofHeads regular.head root) ∧
      ∀ candidate tested, Follows Tree.observes (Tree.ofHeads regular.head root) candidate →
        Follows Tree.observes input tested → ¬ Refines candidate tested := by
  obtain ⟨regular, root, form, stillPruned, compares⟩ :=
    exists_regular_pruning_preserving_suffix_action_sets graph state .send wellFormed depth pruned
  refine ⟨regular, root, form, stillPruned, ?_⟩
  intro candidate tested walks testedWalk
  obtain ⟨reference, originalWalk, restricted⟩ := compares candidate walks
  exact rejects reference candidate tested originalWalk restricted testedWalk

private theorem Prunes.at_residual {graph : Graph Role Label SortName} {resolve : Direction}
    {state : graph.State} {tree residual : T} (pruned : Prunes resolve graph.observe state tree)
    (reached : tree.Reaches residual) : ∃ after, Prunes resolve graph.observe after residual := by
  induction reached with
  | root => exact ⟨state, pruned⟩
  | @next prior alt _ member ih =>
    obtain ⟨current, steps⟩ := ih
    cases visible : prior.head with
    | «end» => rw [visible] at member; cases member
    | choice direction peer first rest =>
      have selected : ObservedStep Tree.observes direction peer alt.label alt.sorts prior alt.next :=
        ⟨_, visible, .choose (by cases alt; simpa only [visible, Head.alternatives] using member)⟩
      obtain ⟨after, _, pruned⟩ := steps.back_step selected
      exact ⟨after, pruned⟩

/-- A bounded output policy exists exactly when some refuting pair has
only finitely many distinct output continuations after normalizing
branch indices and removing unreachable histories. The selected input
tree can have infinitely many distinct continuations. -/
theorem exists_bounded_output_refutation_iff {B : Type}
    (left : Graph Role Label SortName) (a : left.State) (valid : left.WellFormed)
    (right : Observe Role Label SortName B) (b : B) :
    (∃ output input : T, output.HasRegularPresentation ∧
      Prunes .send left.observe a output ∧ Prunes .receive right b input ∧
      ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last → ¬ Refines first last) ↔
    (∃ output input : T, output.normalize.HasFiniteResiduals ∧
      Prunes .send left.observe a output ∧ Prunes .receive right b input ∧
      ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last → ¬ Refines first last) := by
  constructor
  · rintro ⟨_, input, ⟨regular, state, form, rfl⟩, first, last, rejects⟩
    refine ⟨_, input, ?_, first, last, rejects⟩
    rw [Tree.normalize_ofHeads]
    exact Tree.HasRegularPresentation.hasFiniteResiduals ⟨regular, state, form, rfl⟩
  · rintro ⟨output, input, finite, out, inp, rejects⟩
    have pruned := out.normalize
    have unique : ∀ residual, output.normalize.Reaches residual →
        (residual.head.alternatives.map Alternative.label).Nodup := by
      intro residual reachable
      obtain ⟨after, continued⟩ := pruned.at_residual reachable
      obtain ⟨_, observed, rule⟩ := continued.heads
      exact rule.unique (observed ▸ valid after)
    have regular := (Tree.hasRegularPresentation_iff_finiteResiduals
      (Tree.normalize_ofHeads Tree.head output) unique).mpr finite
    exact ⟨_, input, regular, pruned, inp,
      fun first last walks tested => rejects first last ((output.follows_normalize_iff first).mp walks) tested⟩

end Mpst.Scoped.Local.Async
