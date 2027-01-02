import Mpst.Scoped.Async.Pruning.Avoiding

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "BranchTree" => Tree Role Label SortName

/-- Finite state for a safety condition on sequences of direction and
peer pairs. The condition must hold before and after each action. -/
structure SafetyMonitor (Role : Type) where
  State : Type
  states : List State
  allStates : ∀ state, state ∈ states
  stateEq : DecidableEq State
  allowed : State → Prop
  advance : State → Direction → Role → State

/-- Every history in the unfolded tree satisfies the monitor. -/
def Tree.Satisfies (monitor : SafetyMonitor Role) (state : monitor.State) (tree : BranchTree) : Prop :=
  monitor.allowed state ∧
    match tree.head with
    | .end => True
    | .choice direction peer first rest =>
      ∀ alt ∈ first :: rest, Tree.Satisfies monitor (monitor.advance state direction peer) alt.next
coinductive_fixpoint monotonicity by
  intro smaller larger expands state tree safe
  refine ⟨safe.1, ?_⟩
  have tail := safe.2
  cases seen : tree.head with
  | «end» => trivial
  | choice =>
    rw [seen] at tail
    exact fun alt present => expands _ _ (tail alt present)

/-- The monitor state after consuming up to the given number of actions. -/
def Path.runMonitor (monitor : SafetyMonitor Role) :
    Nat → monitor.State → Path (Action Role Label SortName) → monitor.State
  | 0, state, _ => state
  | depth + 1, state, path =>
    match path.atIndex 0 with
    | none => state
    | some action => runMonitor monitor depth (monitor.advance state action.direction action.peer) path.tail

/-- Tree safety is equivalent to checking every finite prefix of every
maximal path through the tree. -/
theorem Tree.satisfies_iff_paths (monitor : SafetyMonitor Role) (state : monitor.State)
    (tree : BranchTree) :
    tree.Satisfies monitor state ↔
      ∀ path, Follows Tree.observes tree path → ∀ depth, monitor.allowed (path.runMonitor monitor depth state) := by
  constructor
  · intro watched path follows depth
    induction depth generalizing tree path state with
    | zero => exact ((Tree.Satisfies.eq_1 monitor state tree).mp watched).1
    | succ depth ih =>
      have safe := (Tree.Satisfies.eq_1 monitor state tree).mp watched
      rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨action, next, head, observed, continues⟩
      · simpa only [Path.runMonitor, ended] using safe.1
      · obtain ⟨_, seen, move⟩ := observed
        change tree.head = _ at seen
        have children := safe.2
        rw [seen] at children
        cases move with
        | choose member =>
          simpa only [Path.runMonitor, head] using ih (monitor.advance state action.direction action.peer) next (children _ member) path.tail continues
  · intro allPaths
    let accepted state (tree : BranchTree) :=
      ∀ path, Follows Tree.observes tree path → ∀ depth, monitor.allowed (path.runMonitor monitor depth state)
    apply Tree.Satisfies.coinduct monitor accepted ?_ state tree allPaths
    intro current before safe
    obtain ⟨path, follows⟩ := Tree.exists_path before
    refine ⟨safe path follows 0, ?_⟩
    cases head : before.head with
    | «end» => trivial
    | choice direction peer first rest =>
      intro alt member path follows depth
      let action : Action Role Label SortName := ⟨direction, peer, alt.label, alt.sorts⟩
      have step : Head.Step direction peer alt.label alt.sorts (.choice direction peer first rest) alt.next := by
        cases alt
        exact .choose member
      have longer : Follows Tree.observes before (.cons action path) :=
        (Follows.eq_1 _ _ _).mpr (.inr ⟨_, alt.next, rfl, ⟨_, head, step⟩, by simpa only [Path.cons_tail]⟩)
      simpa only [Path.runMonitor, Path.cons_head, Path.cons_tail] using safe (.cons action path) longer (depth + 1)

private theorem Pruning.Menu.map_to {A B : Type} {related : A → B → Prop}
    (alts : List (Alternative Label SortName A)) (resume : A → B)
    (links : ∀ alt ∈ alts, related alt.next (resume alt.next)) :
    Pruning.Menu related alts (alts.map (Alternative.map resume)) := by
  induction alts with
  | nil => exact .nil
  | cons first rest ih =>
    obtain ⟨label, sorts, next⟩ := first
    exact .cons rfl rfl (links _ List.mem_cons_self) (ih (fun alt present => links alt (List.mem_cons_of_mem _ present)))

private def CanPrune (graph : Graph Role Label SortName) (monitor : SafetyMonitor Role)
    (resolve : Direction) (state : graph.State × monitor.State) : Prop :=
  ∃ tree, Prunes resolve graph.observe state.1 tree ∧ tree.Satisfies monitor state.2

private def TracksMonitor {GraphState : Type} (monitor : SafetyMonitor Role)
    (state : monitor.State) : Head Role Label SortName (GraphState × monitor.State) → Prop
  | .end => True
  | .choice direction peer first rest =>
    ∀ alt ∈ first :: rest, alt.next.2 = monitor.advance state direction peer

private theorem tracked_pruning_head (graph : Graph Role Label SortName) (monitor : SafetyMonitor Role)
    {resolve : Direction} {state : graph.State × monitor.State} (safe : CanPrune graph monitor resolve state) :
    ∃ head, Pruning.Rule resolve (fun a b => a = b.1 ∧ CanPrune graph monitor resolve b) (graph.head state.1) head ∧
      TracksMonitor monitor state.2 head ∧ ∀ alt ∈ head.alternatives, CanPrune graph monitor resolve alt.next := by
  obtain ⟨tree, pruned, watched⟩ := safe
  obtain ⟨_, observed, rule⟩ := pruned.heads
  change graph.head state.1 = _ at observed
  rw [← observed] at rule
  have children := ((Tree.Satisfies.eq_1 monitor state.2 tree).mp watched).2
  generalize graph.head state.1 = original at rule ⊢
  generalize tree.head = visible at rule children
  cases rule with
  | «end» => exact ⟨.end, .end, trivial, fun _ absent => (List.not_mem_nil absent).elim⟩
  | select chosen =>
    rename_i selected first rest peer
    obtain ⟨alt, present, _, _, prunedTail⟩ := chosen _ List.mem_cons_self
    let advance (source : graph.State) := (source, monitor.advance state.2 resolve peer)
    have safeTail : CanPrune graph monitor resolve (advance alt.next) :=
      ⟨selected.next, prunedTail, children selected List.mem_cons_self⟩
    refine ⟨.choice resolve peer (alt.map advance) [], .select ?_, ?_, ?_⟩
    · intro other included
      obtain rfl := List.mem_singleton.mp included
      exact ⟨alt, present, rfl, rfl, rfl, safeTail⟩
    · intro other included
      obtain rfl := List.mem_singleton.mp included
      rfl
    · intro other included
      obtain rfl := List.mem_singleton.mp included
      exact safeTail
  | retain other menu =>
    rename_i direction first rest selected more peer
    let advance (source : graph.State) := (source, monitor.advance state.2 direction peer)
    have safeTail (alt : Alternative Label SortName graph.State) (present : alt ∈ first :: rest) :
        CanPrune graph monitor resolve (advance alt.next) := by
      obtain ⟨found, member, _, _, next⟩ := menu.forward alt present
      exact ⟨found.next, next, children found member⟩
    refine ⟨.choice direction peer (first.map advance) (rest.map (Alternative.map advance)),
      .retain other (Pruning.Menu.map_to _ advance (fun alt present => ⟨rfl, safeTail alt present⟩)), ?_, ?_⟩
    · intro alt present
      change alt ∈ (first :: rest).map (Alternative.map advance) at present
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp present
      rfl
    · intro alt present
      change alt ∈ (first :: rest).map (Alternative.map advance) at present
      obtain ⟨source, member, rfl⟩ := List.mem_map.mp present
      exact safeTail source member

/-- A finite graph can realize any feasible finite-state safety constraint
by a regular pruning, even when the feasible witness initially depends
on the whole history. The regular presentation records only the graph
state and the state of the safety monitor. -/
theorem exists_regular_pruning_satisfying_monitor (graph : Graph Role Label SortName)
    (monitor : SafetyMonitor Role) (state : graph.State) (start : monitor.State)
    (resolve : Direction) (wellFormed : graph.WellFormed)
    (witness : ∃ tree, Prunes resolve graph.observe state tree ∧ tree.Satisfies monitor start) :
    ∃ (regular : Graph Role Label SortName) (root : regular.State),
      regular.WellFormed ∧ Prunes resolve graph.observe state (Tree.ofHeads regular.head root) ∧
        (Tree.ofHeads regular.head root).Satisfies monitor start := by
  classical
  let Source := graph.State × monitor.State
  let safe := CanPrune graph monitor resolve
  let choose (current : Source) :=
    if allowed : safe current then (tracked_pruning_head graph monitor allowed).choose else .end
  have matchesHead (current : Source) (active : safe current) :
      Pruning.Rule resolve (fun a b => a = b.1 ∧ safe b) (graph.head current.1) (choose current) ∧
      TracksMonitor monitor current.2 (choose current) ∧
        ∀ alt ∈ (choose current).alternatives, safe alt.next := by
    simpa only [choose, dite_eq_left active] using (tracked_pruning_head graph monitor active).choose_spec
  letI := graph.stateEq
  letI := monitor.stateEq
  let regular : Graph Role Label SortName :=
    ⟨Source, graph.states.flatMap (fun a => monitor.states.map (a, ·)),
      fun ⟨a, s⟩ => List.mem_flatMap.mpr ⟨a, graph.allStates a, List.mem_map_of_mem (monitor.allStates s)⟩,
      inferInstance, (state, start), choose⟩
  refine ⟨regular, (state, start), ?_, ?_, ?_⟩
  · intro current
    by_cases active : safe current
    · exact (matchesHead current active).1.unique (wellFormed current.1)
    · simp [regular, choose, active, Head.alternatives]
  · exact Prunes.of_coalgebra resolve choose (fun a b => a = b.1 ∧ safe b)
      (fun a b related => ⟨graph.head a, rfl, related.1.symm ▸ (matchesHead b related.2).1⟩)
      (b := (state, start)) ⟨rfl, witness⟩
  · let related state (tree : BranchTree) := ∃ current : Source,
      safe current ∧ state = current.2 ∧ tree = Tree.ofHeads choose current
    apply Tree.Satisfies.coinduct monitor related ?_ _ _ ⟨(state, start), witness, rfl, rfl⟩
    rintro _ _ ⟨current, allowed, rfl, rfl⟩
    have permitted : monitor.allowed current.2 := by
      obtain ⟨tree, _, safeTree⟩ := allowed
      exact ((Tree.Satisfies.eq_1 monitor current.2 tree).mp safeTree).1
    obtain ⟨_, tracks, next⟩ := matchesHead current allowed
    refine ⟨permitted, ?_⟩
    rw [Tree.head_ofHeads]
    cases visible : choose current with
    | «end» => trivial
    | choice direction peer first rest =>
      rw [visible] at tracks next
      intro alt present
      change alt ∈ (first :: rest).map (Alternative.map (Tree.ofHeads choose)) at present
      obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp present
      exact ⟨original.next, next original belongs, (tracks original belongs).symm, rfl⟩

end Mpst.Scoped.Local.Async
