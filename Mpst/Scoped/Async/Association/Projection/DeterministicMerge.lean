import Mpst.Scoped.Async.Pruning.Schedule
import Mpst.Scoped.Merge.CoinductiveMerge

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "T" => Tree Role Label SortName

/-- The reachable heads of a tree have distinct alternative labels. -/
def Tree.DistinctLabels (tree : T) : Prop :=
  (tree.head.alternatives.map Alternative.label).Nodup ∧
    ∀ alt ∈ tree.head.alternatives, Tree.DistinctLabels alt.next
coinductive_fixpoint monotonicity by
  intro before after included tree ⟨labels, successors⟩
  exact ⟨labels, fun alt present => included _ (successors alt present)⟩

theorem Tree.DistinctLabels.heads {tree : T} (valid : tree.DistinctLabels)
    {head : Head Role Label SortName T} (seen : Tree.observes tree head) :
    (head.alternatives.map Alternative.label).Nodup ∧
      ∀ alt ∈ head.alternatives, Tree.DistinctLabels alt.next := by
  rw [← seen]
  exact Tree.DistinctLabels.eq_1 tree ▸ valid

theorem Tree.DistinctLabels.of_head {tree : T} {head : Head Role Label SortName T}
    (seen : Tree.observes tree head) (labels : (head.alternatives.map Alternative.label).Nodup)
    (children : ∀ alt ∈ head.alternatives, Tree.DistinctLabels alt.next) : tree.DistinctLabels := by
  apply (Tree.DistinctLabels.eq_1 tree).mpr
  rw [seen]
  exact ⟨labels, children⟩

/-- Every operand of a full merge has deterministic heads. Each of its
successors participates in the corresponding continuation merge. -/
theorem _root_.Mpst.Scoped.Local.FullMerge.distinct_trees [DecidableEq Label]
    {operands : List T} {result : T} (merged : FullMerge Tree.observes operands result) :
    result.DistinctLabels ∧ ∀ operand ∈ operands, Tree.DistinctLabels operand := by
  let valid (tree : T) :=
    ∃ operands result, FullMerge Tree.observes operands result ∧ (tree = result ∨ tree ∈ operands)
  have deterministic (tree : T) (known : valid tree) : tree.DistinctLabels := by
    apply Tree.DistinctLabels.coinduct valid ?_ tree known
    rintro tree ⟨operands, result, merged, rfl | member⟩
    · obtain ⟨_, heads, head, observed, visible, groups⟩ := merged.heads
      rw [visible]
      refine ⟨groups.distinct_labels, ?_⟩
      intro alt present
      cases head with
      | «end» => cases present
      | choice _ _ _ _ =>
        have submerge := (groups.2.2.2.2 alt present).2.2
        exact ⟨_, _, submerge, .inl rfl⟩
    · obtain ⟨_, heads, head, observed, visible, groups⟩ := merged.heads
      rw [observed tree member]
      have included : heads tree ∈ operands.map heads := List.mem_map_of_mem member
      cases head with
      | «end» => simp [groups _ included, Head.alternatives]
      | choice direction peer first rest =>
        obtain ⟨_, _, shape, labels⟩ := groups.2.1 (heads tree) included
        refine ⟨by simpa only [shape, Head.alternatives] using labels, ?_⟩
        intro alt present
        obtain ⟨resultAlt, kept, tag⟩ := groups.2.2.1 (heads tree) included alt present
        have contributes := MergeHeads.mem_contributors_iff.mpr ⟨heads tree, included, present, tag⟩
        have submerge := (groups.2.2.2.2 resultAlt kept).2.2
        exact ⟨_, _, submerge, .inr (List.mem_map_of_mem contributes)⟩
  exact ⟨deterministic _ ⟨_, _, merged, .inl rfl⟩,
    fun operand member => deterministic operand ⟨_, _, merged, .inr member⟩⟩

private def distinctObserve : Observe Role Label SortName T :=
  fun tree head => Tree.observes tree head ∧ tree.DistinctLabels

private theorem distinctObserve_functional :
    (distinctObserve (Role := Role) (Label := Label) (SortName := SortName)).Functional :=
  fun {_ _ _} a b => Tree.observes_functional a.1 b.1

private theorem HalfSub.with_distinct_source {first last : T} (valid : first.DistinctLabels)
    (below : HalfSub Tree.observes Tree.observes first last) :
    HalfSub distinctObserve Tree.observes first last := by
  let related (a b : T) := a.DistinctLabels ∧ HalfSub Tree.observes Tree.observes a b
  apply HalfSub.coinduct distinctObserve Tree.observes related ?_ first last ⟨valid, below⟩
  rintro a b ⟨valid, below⟩
  obtain ⟨source, target, observesFirst, observesLast, heads⟩ := below.heads
  have children := (valid.heads observesFirst).2
  refine ⟨source, target, ⟨observesFirst, valid⟩, observesLast, ?_⟩
  cases heads with
  | «end» => exact .end
  | send offers accepts =>
    refine .send ?_ ?_
    · intro alt present
      obtain ⟨matchAlt, found, label, sorts, next⟩ := offers alt present
      exact ⟨matchAlt, found, label, sorts, children alt present, next⟩
    · intro alt present
      obtain ⟨matchAlt, found, label, sorts, next⟩ := accepts alt present
      exact ⟨matchAlt, found, label, sorts, children matchAlt found, next⟩
  | receive accepts =>
    apply Head.Half.receive
    intro alt present
    obtain ⟨matchAlt, found, label, sorts, next⟩ := accepts alt present
    exact ⟨matchAlt, found, label, sorts, children matchAlt found, next⟩

/-- A nonempty family of deterministic trees with a deterministic common
lower bound has a full merge above that bound. -/
theorem _root_.Mpst.Scoped.Local.FullMerge.trees_of_common [DecidableEq Label]
    {operands : List T} {witness : T} (nonempty : operands ≠ [])
    (wellFormed : witness.DistinctLabels)
    (validOperands : ∀ operand ∈ operands, Tree.DistinctLabels operand)
    (bounds : ∀ operand ∈ operands, HalfSub Tree.observes Tree.observes witness operand) :
    ∃ result, FullMerge Tree.observes operands result ∧ HalfSub Tree.observes Tree.observes witness result := by
  have witnessLabels : ∀ {state : T} {head : Head Role Label SortName T},
      distinctObserve state head → (head.alternatives.map Alternative.label).Nodup :=
    fun seen => (seen.2.heads seen.1).1
  have tightened : ∀ operand ∈ operands, HalfSub distinctObserve Tree.observes witness operand :=
    fun operand present => HalfSub.with_distinct_source wellFormed (bounds operand present)
  obtain ⟨heads, _, merged⟩ := FullMerge.of_common (valid := Tree.DistinctLabels)
    Tree.observes_functional distinctObserve_functional
    (fun tree known => ⟨tree.head, rfl, known.heads rfl⟩) witnessLabels
    Tree.ofHeads Tree.head_ofHeads nonempty validOperands tightened
  have below := merged.greatest Tree.observes_functional distinctObserve_functional witnessLabels tightened
  refine ⟨Tree.ofHeads heads operands, merged, ?_⟩
  apply HalfSub.coinduct Tree.observes Tree.observes (HalfSub distinctObserve Tree.observes) ?_ _ _ below
  intro a b proof
  obtain ⟨first, last, seenFirst, seenLast, related⟩ := proof.heads
  exact ⟨first, last, seenFirst.1, seenLast, related⟩

end Mpst.Scoped.Local.Async
