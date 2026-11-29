import Mpst.Scoped.AsyncRegularDecomposition
import Mpst.Scoped.AsyncPruningSchedule

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName

def Head.avoids (head : Local.Head Role Label SortName A) (forbidden : Direction → Role → Prop) : Prop :=
  match head with
  | .end => True
  | .choice direction peer _ _ => ¬ forbidden direction peer

/-- No reachable menu of this unfolded tree has a forbidden action key. -/
def Tree.Avoids (forbidden : Direction → Role → Prop) (tree : BranchTree) : Prop :=
  Head.avoids tree.head forbidden ∧ ∀ alt ∈ tree.head.alternatives, Tree.Avoids forbidden alt.next
coinductive_fixpoint monotonicity by
  intro weaker stronger lift tree allowed
  exact ⟨allowed.1, fun alt present => lift _ (allowed.2 alt present)⟩

/-- Every maximal path of an avoiding tree omits the forbidden actions. -/
theorem Follows.avoids {tree : BranchTree} {path : Path Act} {forbidden : Direction → Role → Prop}
    (follows : Follows Tree.observes tree path) (avoids : tree.Avoids forbidden) :
    ¬ path.Occurs (fun action => forbidden action.direction action.peer) := by
  rintro ⟨index, action, present, forbiddenAction⟩
  induction index generalizing tree path with
  | zero =>
    have advances := (Follows.eq_1 Tree.observes tree path).mp follows
    rcases advances with ⟨finished, _⟩ | ⟨performed, next, emitted, localStep, _⟩
    · rw [finished] at present
      cases present
    · obtain rfl := Option.some.inj (emitted.symm.trans present)
      have allowed := ((Tree.Avoids.eq_1 forbidden tree).mp avoids).1
      obtain ⟨_, visible, action⟩ := localStep
      change tree.head = _ at visible
      rw [visible] at allowed
      cases action
      exact allowed forbiddenAction
  | succ index ih =>
    have advances := (Follows.eq_1 Tree.observes tree path).mp follows
    rcases advances with ⟨finished, _⟩ | ⟨performed, next, _, localStep, suffix⟩
    · rw [Path.eq_end finished] at present
      cases present
    · have allowed := ((Tree.Avoids.eq_1 forbidden tree).mp avoids).2
      obtain ⟨_, visible, action⟩ := localStep
      change tree.head = _ at visible
      rw [visible] at allowed
      cases action with
      | choose member =>
        exact ih suffix (allowed _ member) present

theorem Tree.avoids_of_paths {forbidden : Direction → Role → Prop} {tree : BranchTree}
    (allPaths : ∀ path, Follows Tree.observes tree path →
      ¬ path.Occurs (fun action => forbidden action.direction action.peer)) :
    tree.Avoids forbidden := by
  let safe (tree : BranchTree) :=
    ∀ path, Follows Tree.observes tree path → ¬ path.Occurs (fun action => forbidden action.direction action.peer)
  apply Tree.Avoids.coinduct forbidden safe ?_ tree allPaths
  intro current retained
  cases root : current.head with
  | «end» =>
    exact ⟨trivial, fun _ missing => (List.not_mem_nil missing).elim⟩
  | choice direction peer first rest =>
    have extend (alt : Alternative Label SortName BranchTree) (member : alt ∈ first :: rest)
        (path : Path Act) (suffix : Follows Tree.observes alt.next path) :
        Follows Tree.observes current (Path.cons ⟨direction, peer, alt.label, alt.sorts⟩ path) := by
      have step : Head.Step direction peer alt.label alt.sorts (.choice direction peer first rest) alt.next := by
        cases alt
        exact .choose member
      exact (Follows.eq_1 _ _ _).mpr
        (.inr ⟨⟨direction, peer, alt.label, alt.sorts⟩, alt.next, rfl, ⟨_, root, step⟩,
          by simpa only [Path.cons_tail] using suffix⟩)
    refine ⟨?_, ?_⟩
    · intro banned
      obtain ⟨path, follows⟩ := Tree.exists_path first.next
      exact retained _ (extend first List.mem_cons_self path follows)
        ⟨0, ⟨direction, peer, first.label, first.sorts⟩, rfl, banned⟩
    · intro alt member path follows present
      exact retained _ (extend alt member path follows) (Path.occurs_cons.mpr (.inr present))

private theorem avoids_map (head : Local.Head Role Label SortName A) (f : A → B)
    (forbidden : Direction → Role → Prop) :
    Head.avoids (head.map f) forbidden = Head.avoids head forbidden := by
  cases head <;> rfl

private theorem Pruning.Menu.refl {related : A → A → Prop} (alts : List (Alternative Label SortName A))
    (continuations : ∀ alt ∈ alts, related alt.next alt.next) :
    Pruning.Menu related alts alts := by
  induction alts with
  | nil => exact .nil
  | cons head rest ih =>
    obtain ⟨label, sorts, next⟩ := head
    exact .cons rfl rfl (continuations _ List.mem_cons_self)
      (ih (fun alt offered => continuations alt (List.mem_cons_of_mem _ offered)))

private theorem Pruning.Menu.labels {related : A → B → Prop}
    {source : List (Alternative Label SortName A)} {target : List (Alternative Label SortName B)}
    (same : Pruning.Menu related source target) :
    source.map Alternative.label = target.map Alternative.label := by
  induction same with
  | nil => rfl
  | cons label _ _ _ ih => simp [label, ih]

private theorem Pruning.Rule.unique {resolve : Direction} {related : A → B → Prop}
    {source : Local.Head Role Label SortName A} {target : Local.Head Role Label SortName B}
    (rule : Pruning.Rule resolve related source target)
    (form : (source.alternatives.map Alternative.label).Nodup) : (target.alternatives.map Alternative.label).Nodup := by
  cases rule with
  | «end» => exact List.nodup_nil
  | select _ => simp [Local.Head.alternatives]
  | retain _ menu => exact menu.labels ▸ form

private def SafePruning (graph : Graph Role Label SortName) (resolve : Direction)
    (forbidden : Direction → Role → Prop) (state : graph.State) : Prop :=
  ∃ tree, Prunes resolve graph.observe state tree ∧ tree.Avoids forbidden

private theorem safe_head {graph : Graph Role Label SortName} {resolve : Direction}
    {forbidden : Direction → Role → Prop} {state : graph.State}
    (safe : SafePruning graph resolve forbidden state) :
    ∃ head, Pruning.Rule resolve (fun a b => a = b ∧ SafePruning graph resolve forbidden b)
      (graph.head state) head ∧ Head.avoids head forbidden ∧
        ∀ alt ∈ head.alternatives, SafePruning graph resolve forbidden alt.next := by
  obtain ⟨tree, pruned, avoids⟩ := safe
  obtain ⟨_, observed, shape⟩ := pruned.heads
  change graph.head state = _ at observed
  rw [← observed] at shape
  have allowed := (Tree.Avoids.eq_1 forbidden tree).mp avoids
  generalize graph.head state = original at shape ⊢
  generalize tree.head = visible at shape allowed
  cases shape with
  | «end» => exact ⟨.end, .end, trivial, fun _ absent => (List.not_mem_nil absent).elim⟩
  | select covered =>
    obtain ⟨alt, inSource, _, _, together⟩ := covered _ List.mem_cons_self
    have remains : SafePruning graph resolve forbidden alt.next :=
      ⟨_, together, allowed.2 _ List.mem_cons_self⟩
    refine ⟨.choice resolve _ alt [], .select ?_, allowed.1, ?_⟩
    · intro member included
      obtain rfl := List.mem_singleton.mp included
      exact ⟨_, inSource, rfl, rfl, rfl, remains⟩
    · intro member included
      obtain rfl := List.mem_singleton.mp included
      exact remains
  | retain other menus =>
    rename_i direction first rest selected more peer
    have remains : ∀ alt ∈ first :: rest, SafePruning graph resolve forbidden alt.next := by
      intro alt included
      obtain ⟨later, present, _, _, still⟩ := menus.forward alt included
      exact ⟨later.next, still, allowed.2 later present⟩
    exact ⟨.choice direction peer first rest,
      .retain other (Pruning.Menu.refl _ (fun alt member => ⟨rfl, remains alt member⟩)), allowed.1, remains⟩

/-- An absence constraint on a finite graph has a regular pruning witness.
At each reachable state one permitted pruning head and its safe
successors suffice, even if the supplied witness uses unbounded history. -/
theorem exists_regular_avoiding_pruning (graph : Graph Role Label SortName) (state : graph.State)
    (resolve : Direction) (forbidden : Direction → Role → Prop) (wellFormed : graph.WellFormed)
    (witness : ∃ tree, Prunes resolve graph.observe state tree ∧ tree.Avoids forbidden) :
    ∃ (regular : Graph Role Label SortName) (root : regular.State),
      regular.WellFormed ∧ Prunes resolve graph.observe state (Tree.ofHeads regular.head root) ∧
        (Tree.ofHeads regular.head root).Avoids forbidden := by
  classical
  let safe := SafePruning graph resolve forbidden
  let choose (current : graph.State) :=
    if allowed : safe current then (safe_head allowed).choose else .end
  have matchesHead (current : graph.State) (active : safe current) :
      Pruning.Rule resolve (fun a b => a = b ∧ safe b) (graph.head current) (choose current) ∧
      Head.avoids (choose current) forbidden ∧
        ∀ alt ∈ (choose current).alternatives, safe alt.next := by
    simpa only [choose, dite_eq_left active] using (safe_head active).choose_spec
  let regular : Graph Role Label SortName := { graph with head := choose }
  refine ⟨regular, state, ?_, ?_, ?_⟩
  · intro current
    by_cases active : safe current
    · exact (matchesHead current active).1.unique (wellFormed current)
    · simp [regular, choose, active, Local.Head.alternatives]
  · exact Prunes.of_coalgebra resolve choose (fun a b => a = b ∧ safe b)
      (fun a b next => ⟨graph.head a, rfl, next.1.symm ▸ (matchesHead b next.2).1⟩)
      (b := state) ⟨rfl, witness⟩
  · let related (tree : BranchTree) := ∃ s, safe s ∧ tree = Tree.ofHeads choose s
    apply Tree.Avoids.coinduct forbidden related ?_ _ ⟨state, witness, rfl⟩
    rintro _ ⟨current, active, rfl⟩
    obtain ⟨_, allowed, continues⟩ := matchesHead current active
    rw [Tree.head_ofHeads, avoids_map, Local.Head.alternatives_map]
    refine ⟨allowed, ?_⟩
    intro alt present
    obtain ⟨before, original, rfl⟩ := List.mem_map.mp present
    exact ⟨before.next, continues before original, rfl⟩

end Mpst.Scoped.Local.Async
