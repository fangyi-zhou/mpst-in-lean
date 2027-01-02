import Mpst.Scoped.Async.Pruning.Avoiding
import Mpst.Scoped.Async.Subtyping.RefutationPrefix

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

/-- Matching menus preserve the path prefix. A comparison at the cut
supplies the corresponding original suffix and its action keys. -/
theorem Tree.MatchesThrough.restricts_paths {related : BranchTree → BranchTree → Prop} {condition : BranchTree → Prop}
    {depth : Nat} {left right : BranchTree} {path : Linear}
    (matching : left.MatchesThrough related depth right) (atCut : right.ForallAtCut condition depth)
    (restricts : ∀ {new original}, related new original → condition original →
      ∀ path, Follows Tree.observes new path → ∃ witness, Follows Tree.observes original witness ∧ path.ActionSubset witness)
    (follows : Follows Tree.observes left path) :
    ∃ original, Follows Tree.observes right original ∧ Path.Restricts depth original path := by
  induction depth generalizing left right path with
  | zero => exact restricts matching atCut path follows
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
  refine ⟨regular, root, form, stillPruned, fun path follows => matching.restricts_paths followsAtCut ?_ follows⟩
  intro new original avoids visible path walked
  exact ⟨reference original, visible, (avoids_omittedBy_iff.mp avoids) path walked⟩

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

private theorem covering_at_cut_of_separation {tree : BranchTree} (depth : Nat)
    (separates : ∀ first last, Follows Tree.observes tree first → Follows Tree.observes tree last →
      (∀ index, index < depth → first.atIndex index = last.atIndex index) → first = last) :
    tree.ForallAtCut Tree.HasCoveringPath depth := by
  induction depth generalizing tree with
  | zero =>
    obtain ⟨reference, follows⟩ := Tree.exists_path tree
    refine ⟨reference, follows, fun path compared => ?_⟩
    rw [separates path reference compared follows (fun _ absent => (Nat.not_lt_zero _ absent).elim)]
    exact fun _ _ present => present
  | succ depth ih =>
    intro alt present
    apply ih
    intro first last followsFirst followsLast agrees
    cases visible : tree.head with
    | «end» =>
      rw [visible] at present
      exact (List.not_mem_nil present).elim
    | choice direction peer firstAlt rest =>
      rw [visible] at present
      apply (Path.cons_injective (separates _ _ (follows_cons visible present followsFirst)
        (follows_cons visible present followsLast) ?_)).2
      intro index inside
      cases index with
      | zero => rfl
      | succ index => exact agrees index (Nat.lt_of_succ_lt_succ inside)

private theorem exists_list_bound {A : Type} (items : List A) (measure : A → Nat) :
    ∃ upper, ∀ item ∈ items, measure item ≤ upper := by
  induction items with
  | nil => exact ⟨0, fun _ absent => (List.not_mem_nil absent).elim⟩
  | cons first rest ih =>
    obtain ⟨upper, bounds⟩ := ih
    refine ⟨max (measure first) upper, fun item present => ?_⟩
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (bounds item later) (Nat.le_max_right _ _)

private theorem exists_separating_depth (paths : List Linear) :
    ∃ depth, ∀ first ∈ paths, ∀ last ∈ paths,
      (∀ index, index < depth → first.atIndex index = last.atIndex index) → first = last := by
  classical
  have differentIndex {first last : Linear} (different : first ≠ last) :
      ∃ index, first.atIndex index ≠ last.atIndex index :=
    Classical.not_forall.mp (fun same => different (Path.ext (funext same)))
  let measure (pair : Linear × Linear) :=
    if different : pair.1 ≠ pair.2 then (differentIndex different).choose + 1 else 0
  let pairs := paths.flatMap fun first => paths.map (fun last => (first, last))
  obtain ⟨depth, bound⟩ := exists_list_bound pairs measure
  refine ⟨depth, fun first firstMem last lastMem agrees => ?_⟩
  apply Classical.byContradiction
  intro different
  have upper := bound (first, last) (List.mem_flatMap.mpr ⟨first, firstMem, List.mem_map_of_mem lastMem⟩)
  have inside : (differentIndex different).choose < depth := by
    change (differentIndex different).choose + 1 ≤ depth
    simpa only [measure, dite_eq_left different] using upper
  exact (differentIndex different).choose_spec (agrees _ inside)

/-- Finite families of maximal paths admit cuts that distinguish their
paths and preserve every cross-family refutation. -/
theorem exists_covering_cuts_of_finite_paths {output input : BranchTree}
    (firstPaths lastPaths : List Linear)
    (listsOutput : ∀ path, Follows Tree.observes output path → path ∈ firstPaths)
    (listsInput : ∀ path, Follows Tree.observes input path → path ∈ lastPaths)
    (rejects : ∀ first last, Follows Tree.observes output first →
      Follows Tree.observes input last → ¬ Refines first last) :
    ∃ ld rd, output.ForallAtCut Tree.HasCoveringPath ld ∧ input.ForallAtCut Tree.HasCoveringPath rd ∧
      ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
        ∀ candidate target, Path.Restricts ld first candidate → Path.Restricts rd last target →
          ¬ Refines candidate target := by
  classical
  let remains (p : Linear × Linear) (ld rd : Nat) : Prop := ∀ first last,
    Path.Restricts ld p.1 first → Path.Restricts rd p.2 last → ¬ Refines first last
  have certificate (p : Linear × Linear) (failed : ¬ Refines p.1 p.2) :
      ∃ ld rd, remains p ld rd := (not_refines_iff_refutes.mp failed).exists_restrictions
  let measure (p : Linear × Linear) :=
    if failed : ¬ Refines p.1 p.2 then
      max (certificate p failed).choose (certificate p failed).choose_spec.choose
    else 0
  let pairs := firstPaths.flatMap fun first => lastPaths.map (fun last => (first, last))
  obtain ⟨bound, bounds⟩ := exists_list_bound pairs measure
  obtain ⟨sepFirst, separatesFirst⟩ := exists_separating_depth firstPaths
  obtain ⟨sepLast, separatesLast⟩ := exists_separating_depth lastPaths
  let ld := max bound sepFirst
  let rd := max bound sepLast
  refine ⟨ld, rd, ?_, ?_, ?_⟩
  · refine covering_at_cut_of_separation ld (fun first last followsFirst followsLast agrees => ?_)
    exact separatesFirst first (listsOutput first followsFirst) last (listsOutput last followsLast)
      (fun index inside => agrees index (Nat.lt_of_lt_of_le inside (Nat.le_max_right _ _)))
  · refine covering_at_cut_of_separation rd (fun first last followsFirst followsLast agrees => ?_)
    exact separatesLast first (listsInput first followsFirst) last (listsInput last followsLast)
      (fun index inside => agrees index (Nat.lt_of_lt_of_le inside (Nat.le_max_right _ _)))
  · intro first last followsFirst followsLast candidate target restrictFirst restrictLast
    let pair := (first, last)
    have fails : ¬ Refines pair.1 pair.2 := rejects first last followsFirst followsLast
    have member : pair ∈ pairs :=
      List.mem_flatMap.mpr ⟨first, listsOutput first followsFirst,
        List.mem_map_of_mem (listsInput last followsLast)⟩
    have upper : max (certificate pair fails).choose (certificate pair fails).choose_spec.choose ≤ bound := by
      simpa only [measure, dite_eq_left fails] using bounds pair member
    have leftBound : (certificate pair fails).choose ≤ ld :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans upper (Nat.le_max_left _ _))
    have rightBound : (certificate pair fails).choose_spec.choose ≤ rd :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans upper (Nat.le_max_left _ _))
    exact (certificate pair fails).choose_spec.choose_spec candidate target
      (restrictFirst.of_le leftBound) (restrictLast.of_le rightBound)

/-- Finite refuting path families have regular pruning witnesses. -/
theorem exists_regular_refutation_of_finite_paths
    (left right : TypeGraph) (a : left.State) (b : right.State)
    (leftForm : left.WellFormed) (rightForm : right.WellFormed) {output input : BranchTree}
    (prunesOutput : Prunes .send left.observe a output) (prunesInput : Prunes .receive right.observe b input)
    (firstPaths lastPaths : List Linear)
    (listsOutput : ∀ path, Follows Tree.observes output path → path ∈ firstPaths)
    (listsInput : ∀ path, Follows Tree.observes input path → path ∈ lastPaths)
    (rejects : ∀ first last, Follows Tree.observes output first →
      Follows Tree.observes input last → ¬ Refines first last) :
    ∃ (so : TypeGraph) (soRoot : so.State) (si : TypeGraph) (siRoot : si.State),
      so.WellFormed ∧ si.WellFormed ∧
        Prunes .send left.observe a (Tree.ofHeads so.head soRoot) ∧
        Prunes .receive right.observe b (Tree.ofHeads si.head siRoot) ∧
        ∀ first last, Follows Tree.observes (Tree.ofHeads so.head soRoot) first →
          Follows Tree.observes (Tree.ofHeads si.head siRoot) last → ¬ Refines first last := by
  obtain ⟨ld, rd, outputCuts, inputCuts, stillRejects⟩ :=
    exists_covering_cuts_of_finite_paths firstPaths lastPaths listsOutput listsInput rejects
  exact exists_regular_refutation_of_cut_restrictions left right a b leftForm rightForm ld rd
    prunesOutput prunesInput outputCuts inputCuts stillRejects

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
  apply exists_regular_refutation_of_finite_paths left right a b leftForm rightForm prunesOutput prunesInput
    [first] [last]
  · exact fun path follows => List.mem_singleton.mpr (uniqueOutput path follows)
  · exact fun path follows => List.mem_singleton.mpr (uniqueInput path follows)
  · intro p q fp fq
    rwa [uniqueOutput p fp, uniqueInput q fq]

end Mpst.Scoped.Local.Async
