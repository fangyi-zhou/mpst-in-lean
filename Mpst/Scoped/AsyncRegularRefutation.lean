import Mpst.Scoped.AsyncAvoidingPruning
import Mpst.Scoped.AsyncRefutationPrefix

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act
local notation "TypeGraph" => Graph Role Label SortName

private def omittedBy (path : Linear) (direction : Direction) (peer : Role) : Prop :=
  ¬ path.Occurs (fun action => action.direction = direction ∧ action.peer = peer)

private theorem avoids_omittedBy_iff {tree : BranchTree} {reference : Linear} :
    tree.Avoids (omittedBy reference) ↔
      ∀ path, Follows Tree.observes tree path → path.ActionSubset reference := by
  classical
  constructor
  · intro avoids path follows direction peer occurs
    obtain ⟨index, action, present, atDirection, atPeer⟩ := occurs
    apply Classical.byContradiction
    intro missing
    apply follows.avoids avoids
    exact ⟨index, action, present, by simpa only [omittedBy, atDirection, atPeer] using missing⟩
  · intro subsets
    apply Tree.avoids_of_paths
    rintro path follows ⟨index, action, present, missing⟩
    exact missing (subsets path follows action.direction action.peer ⟨index, action, present, rfl, rfl⟩)

private theorem Tree.ForallAtCut.mono {condition stronger : BranchTree → Prop} {depth : Nat} {tree : BranchTree}
    (atCut : tree.ForallAtCut condition depth) (lift : ∀ t, condition t → stronger t) :
    tree.ForallAtCut stronger depth := by
  induction depth generalizing tree with
  | zero => exact lift tree atCut
  | succ depth ih => exact fun alt member => ih (atCut alt member)

private theorem restricts_refl (depth : Nat) (path : Linear) : Path.Restricts depth path path := by
  induction depth generalizing path with
  | zero => exact fun _ _ occurs => occurs
  | succ depth ih => exact ⟨rfl, ih path.tail⟩

private theorem follows_cons {tree : BranchTree} {direction : Direction} {peer : Role}
    {first alt : Alternative Label SortName BranchTree} {rest : List (Alternative Label SortName BranchTree)}
    {path : Linear} (visible : tree.head = .choice direction peer first rest)
    (member : alt ∈ first :: rest) (follows : Follows Tree.observes alt.next path) :
    Follows Tree.observes tree (.cons ⟨direction, peer, alt.label, alt.sorts⟩ path) := by
  refine (Follows.eq_1 _ _ _).mpr (.inr ⟨_, alt.next, rfl, ⟨_, visible, ?_⟩, ?_⟩)
  · cases alt
    exact .choose member
  · simpa only [Path.cons_tail] using follows

private theorem follows_restricts {reference : BranchTree → Linear}
    {depth : Nat} {left right : BranchTree} {path : Linear}
    (matching : left.MatchesThrough (fun a b => a.Avoids (omittedBy (reference b))) depth right)
    (atCut : right.ForallAtCut (fun tree => Follows Tree.observes tree (reference tree)) depth)
    (follows : Follows Tree.observes left path) :
    ∃ original, Follows Tree.observes right original ∧ Path.Restricts depth original path := by
  induction depth generalizing left right path with
  | zero => exact ⟨reference right, atCut, (avoids_omittedBy_iff.mp matching) path follows⟩
  | succ depth ih =>
    have step := (Follows.eq_1 _ _ _).mp follows
    cases before : left.head <;> cases after : right.head <;>
      simp only [Tree.MatchesThrough, Tree.ForallAtCut, before, after, Local.Head.alternatives] at matching atCut
    · rcases step with ⟨ended, _⟩ | ⟨_, _, _, ⟨head, seen, move⟩, _⟩
      · obtain rfl := Path.eq_end ended
        exact ⟨.end, (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, after⟩), restricts_refl _ _⟩
      · change left.head = head at seen
        rw [before] at seen
        subst head
        cases move
    · rename_i dir peer first rest otherDir otherPeer otherFirst otherRest
      obtain ⟨rfl, rfl, menus⟩ := matching
      rcases step with ⟨_, seen⟩ | ⟨action, next, atHead, ⟨head, seen, move⟩, followsTail⟩
      · change left.head = .end at seen
        rw [before] at seen
        cases seen
      · change left.head = head at seen
        rw [before] at seen
        subst head
        cases action with
        | mk actDir actPeer label sorts =>
          cases move with
          | choose member =>
            obtain ⟨alt, offered, sameLabel, sameSorts, continues⟩ := menus.forward ⟨label, sorts, next⟩ member
            obtain ⟨original, followsOrig, restricted⟩ := ih continues (atCut alt offered) followsTail
            refine ⟨_, follows_cons after offered followsOrig, ?_⟩
            refine ⟨?_, by simpa only [Path.cons_tail] using restricted⟩
            simpa only [Path.cons_head, ← sameLabel, ← sameSorts] using atHead

/-- Some maximal path contains every action key that can occur on any path of the tree. -/
def Tree.HasCoveringPath (tree : BranchTree) : Prop :=
  ∃ reference, Follows Tree.observes tree reference ∧
    ∀ path, Follows Tree.observes tree path → path.ActionSubset reference

/-- At each cut, a reference suffix that contains the keys of every possible
suffix bounds the action sets of the regularized paths. -/
theorem exists_regular_pruning_restricting_paths (graph : TypeGraph) (state : graph.State)
    (resolve : Direction) (wellFormed : graph.WellFormed) (depth : Nat) {tree : BranchTree}
    (pruned : Prunes resolve graph.observe state tree)
    (atCut : tree.ForallAtCut Tree.HasCoveringPath depth) :
    ∃ (regular : TypeGraph) (root : regular.State),
      regular.WellFormed ∧ Prunes resolve graph.observe state (Tree.ofHeads regular.head root) ∧
        ∀ path, Follows Tree.observes (Tree.ofHeads regular.head root) path →
          ∃ original, Follows Tree.observes tree original ∧ Path.Restricts depth original path := by
  classical
  let reference (t : BranchTree) : Linear :=
    if valid : t.HasCoveringPath then valid.choose else .end
  have followsAtCut : tree.ForallAtCut (fun t => Follows Tree.observes t (reference t)) depth :=
    atCut.mono (fun t valid => by
      simpa only [reference, dite_eq_left valid] using valid.choose_spec.1)
  have avoidsAtCut : tree.ForallAtCut (fun t => t.Avoids (omittedBy (reference t))) depth :=
    atCut.mono (fun t valid => by
      apply avoids_omittedBy_iff.mpr
      simpa only [reference, dite_eq_left valid] using valid.choose_spec.2)
  obtain ⟨regular, root, form, stillPruned, matching⟩ :=
    exists_regular_pruning_matching_cut graph state resolve (fun t => omittedBy (reference t))
      wellFormed depth pruned avoidsAtCut
  exact ⟨regular, root, form, stillPruned, fun _ follows => follows_restricts matching followsAtCut follows⟩

/-- Separate finite cuts suffice to regularize a refuting pair if the path
restrictions there preserve every refutation. -/
theorem exists_regular_refutation_of_cut_restrictions
    (left right : TypeGraph) (a : left.State) (b : right.State)
    (leftForm : left.WellFormed) (rightForm : right.WellFormed)
    (leftDepth rightDepth : Nat) {output input : BranchTree}
    (prunesOutput : Prunes .send left.observe a output) (prunesInput : Prunes .receive right.observe b input)
    (outputCut : output.ForallAtCut Tree.HasCoveringPath leftDepth)
    (inputCut : input.ForallAtCut Tree.HasCoveringPath rightDepth)
    (rejects : ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
      ∀ candidate target, Path.Restricts leftDepth first candidate → Path.Restricts rightDepth last target →
        ¬ Refines candidate target) :
    ∃ (so : TypeGraph) (soRoot : so.State) (si : TypeGraph) (siRoot : si.State),
      so.WellFormed ∧ si.WellFormed ∧
        Prunes .send left.observe a (Tree.ofHeads so.head soRoot) ∧
        Prunes .receive right.observe b (Tree.ofHeads si.head siRoot) ∧
        ∀ first last, Follows Tree.observes (Tree.ofHeads so.head soRoot) first →
          Follows Tree.observes (Tree.ofHeads si.head siRoot) last → ¬ Refines first last := by
  obtain ⟨so, soRoot, soForm, soPrunes, comparesOutput⟩ :=
    exists_regular_pruning_restricting_paths left a .send leftForm leftDepth prunesOutput outputCut
  obtain ⟨si, siRoot, siForm, siPrunes, comparesInput⟩ :=
    exists_regular_pruning_restricting_paths right b .receive rightForm rightDepth prunesInput inputCut
  refine ⟨so, soRoot, si, siRoot, soForm, siForm, soPrunes, siPrunes, ?_⟩
  intro candidate target followsCandidate followsTarget
  obtain ⟨first, followsFirst, candidateRestricted⟩ := comparesOutput candidate followsCandidate
  obtain ⟨last, followsLast, targetRestricted⟩ := comparesInput target followsTarget
  exact rejects first last followsFirst followsLast candidate target candidateRestricted targetRestricted

private theorem covering_at_cut_of_unique {tree : BranchTree}
    (unique : ∀ first last, Follows Tree.observes tree first → Follows Tree.observes tree last → first = last)
    (depth : Nat) : tree.ForallAtCut Tree.HasCoveringPath depth := by
  induction depth generalizing tree with
  | zero =>
    obtain ⟨reference, follows⟩ := Tree.exists_path tree
    refine ⟨reference, follows, fun path compared => ?_⟩
    rw [unique path reference compared follows]
    exact fun _ _ present => present
  | succ depth ih =>
    intro alt present
    apply ih
    intro first last followsFirst followsLast
    cases visible : tree.head with
    | «end» =>
      rw [visible] at present
      exact (List.not_mem_nil present).elim
    | choice direction peer firstAlt rest =>
      rw [visible] at present
      exact (Path.cons_injective (unique _ _
        (follows_cons visible present followsFirst) (follows_cons visible present followsLast))).2

/-- A refuting pair of single-path prunings of finite graphs has regular
witnesses, even if its original pruning choices depend on unbounded history. -/
theorem exists_regular_refutation_of_unique_paths
    (left right : TypeGraph) (a : left.State) (b : right.State)
    (leftForm : left.WellFormed) (rightForm : right.WellFormed) {output input : BranchTree}
    (prunesOutput : Prunes .send left.observe a output) (prunesInput : Prunes .receive right.observe b input)
    {first last : Linear}
    (uniqueOutput : ∀ path, Follows Tree.observes output path → path = first)
    (uniqueInput : ∀ path, Follows Tree.observes input path → path = last)
    (rejects : ¬ Refines first last) :
    ∃ (so : TypeGraph) (soRoot : so.State) (si : TypeGraph) (siRoot : si.State),
      so.WellFormed ∧ si.WellFormed ∧
        Prunes .send left.observe a (Tree.ofHeads so.head soRoot) ∧
        Prunes .receive right.observe b (Tree.ofHeads si.head siRoot) ∧
        ∀ first last, Follows Tree.observes (Tree.ofHeads so.head soRoot) first →
          Follows Tree.observes (Tree.ofHeads si.head siRoot) last → ¬ Refines first last := by
  obtain ⟨ld, rd, remains⟩ := (not_refines_iff_refutes.mp rejects).exists_restrictions
  apply exists_regular_refutation_of_cut_restrictions left right a b leftForm rightForm ld rd
    prunesOutput prunesInput
  · exact covering_at_cut_of_unique
      (fun p q fp fq => (uniqueOutput p fp).trans (uniqueOutput q fq).symm) ld
  · exact covering_at_cut_of_unique
      (fun p q fp fq => (uniqueInput p fp).trans (uniqueInput q fq).symm) rd
  · intro p q fp fq
    rw [uniqueOutput p fp, uniqueInput q fq]
    exact remains

end Mpst.Scoped.Local.Async
