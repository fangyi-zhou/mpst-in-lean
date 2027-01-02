import Mpst.Scoped.Merge.CoinductiveMerge
import Mpst.Scoped.Async.Association.Context.Input
import Mpst.Scoped.Async.Association.Receive.Context

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type} [DecidableEq Label]

local notation "T" => Tree Role Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "H" => Head Role Label SortName T
local notation "Merged" => FullMerge (Tree.observes (Role := Role) (Label := Label) (SortName := SortName))
local notation "Pair" => T × T

variable {peer : Role} {label : Label} {sorts : List SortName}

private theorem tree_merge_heads {inputs : List T} {output : T} (merged : Merged inputs output) :
    inputs ≠ [] ∧ MergeHeads Merged (inputs.map Tree.head) output.head := by
  obtain ⟨nonempty, headOf, head, observed, visible, rules⟩ := merged.heads
  have same : inputs.map headOf = inputs.map Tree.head :=
    List.map_congr_left (fun tree member => (observed tree member).symm)
  exact ⟨nonempty, same ▸ visible.symm ▸ rules⟩

private theorem receive_at_merged_head {pairs : List Pair} {before : T}
    {first : Alt} {rest : List Alt}
    (nonempty : pairs ≠ [])
    (view : Tree.observes before (.choice .receive peer first rest))
    (merged : MergeHeads Merged ((pairs.map Prod.fst).map Tree.head) (.choice .receive peer first rest))
    (cuts : ∀ pair ∈ pairs, ReceiveContext Tree.observes peer label sorts pair.1 pair.2) :
    ∃ after, Merged (pairs.map Prod.snd) after ∧ ReceiveContext Tree.observes peer label sorts before after := by
  obtain ⟨_, shapes, covers, _, branches⟩ := merged
  have offered (pair : Pair) (present : pair ∈ pairs) :
      (⟨label, sorts, pair.2⟩ : Alt) ∈ pair.1.head.alternatives ∧
      (pair.1.head.alternatives.map Alternative.label).Nodup := by
    have member := List.mem_map_of_mem (f := Tree.head)
      (List.mem_map_of_mem (f := fun pair : Pair => pair.1) present)
    obtain ⟨head, tail, seen, unique⟩ := shapes _ member
    exact ⟨by
      rw [seen]
      exact (cuts pair present).target_step _ _ _ _ Tree.observes_functional seen,
      by rw [seen]; exact unique⟩
  obtain ⟨pair, present⟩ := List.exists_mem_of_ne_nil pairs nonempty
  have headMember := List.mem_map_of_mem (f := Tree.head)
    (List.mem_map_of_mem (f := fun pair : Pair => pair.1) present)
  obtain ⟨branch, branchMember, sameLabel⟩ := covers _ headMember _ (offered pair present).1
  change label = branch.label at sameLabel
  let group := MergeHeads.contributors ((pairs.map Prod.fst).map Tree.head) branch.label
  obtain ⟨_, sameSorts, joined⟩ := branches branch branchMember
  have inGroup : (⟨label, sorts, pair.2⟩ : Alt) ∈ group :=
    MergeHeads.mem_contributors_iff.mpr ⟨_, headMember, (offered pair present).1, sameLabel⟩
  have payload : sorts = branch.sorts := sameSorts _ inGroup
  have groupEq : group.map Alternative.next = pairs.map Prod.snd := by
    have filtered (p : Pair) (member : p ∈ pairs) :
        p.1.head.alternatives.filter (fun alt => decide (alt.label = branch.label)) = [⟨label, sorts, p.2⟩] := by
      rw [← sameLabel]
      exact Alternative.filter_label_eq_singleton (offered p member).2 (offered p member).1
    change (MergeHeads.contributors ((pairs.map Prod.fst).map Tree.head) branch.label).map Alternative.next = _
    simp only [MergeHeads.contributors, List.map_flatMap, List.flatMap_map]
    conv => rhs; rw [List.map_eq_flatMap]
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro p member
    simp only [filtered p member, List.map_cons, List.map_nil]
  have chosen : (⟨label, sorts, branch.next⟩ : Alt) ∈ first :: rest := by
    cases branch
    cases sameLabel
    cases payload
    exact branchMember
  exact ⟨branch.next, groupEq ▸ joined, .consume ⟨_, view, .choose chosen⟩⟩

private def replaceNext (update : Alt → T) (alt : Alt) : Alt :=
  alt.map (fun _ => update alt)

private def replaceHead (update : Alt → T) : H → H
  | .end => .end
  | .choice direction peer first rest => .choice direction peer (replaceNext update first) (rest.map (replaceNext update))

omit [DecidableEq Label] in
private theorem replaceHead_alternatives (update : Alt → T) (head : H) :
    (replaceHead update head).alternatives = head.alternatives.map (replaceNext update) := by
  cases head <;> rfl

omit [DecidableEq Label] in
private theorem replaceHead_labels (update : Alt → T) (head : H) :
    (replaceHead update head).alternatives.map Alternative.label = head.alternatives.map Alternative.label := by
  simp only [replaceHead_alternatives, List.map_map]
  rfl

private def pairedContinuations (pairs : List Pair) (update : Pair → Alt → T) (tag : Label) : List Pair :=
  pairs.flatMap fun pair =>
    (pair.1.head.alternatives.filter fun alt => decide (alt.label = tag)).map fun alt => (alt.next, update pair alt)

private theorem pairedContinuations_before (pairs : List Pair) (update : Pair → Alt → T) (tag : Label) :
    (pairedContinuations pairs update tag).map Prod.fst =
      (MergeHeads.contributors ((pairs.map Prod.fst).map Tree.head) tag).map Alternative.next := by
  simp only [pairedContinuations, MergeHeads.contributors, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

private theorem edited_contributors {pairs : List Pair} {update : Pair → Alt → T} (tag : Label)
    (preserves : ∀ pair ∈ pairs, pair.2.head = replaceHead (update pair) pair.1.head) :
    MergeHeads.contributors ((pairs.map Prod.snd).map Tree.head) tag =
      pairs.flatMap fun pair =>
        (pair.1.head.alternatives.filter fun alt => decide (alt.label = tag)).map (replaceNext (update pair)) := by
  simp only [MergeHeads.contributors, List.flatMap_def, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro pair present
  simp only [Function.comp_apply]
  rw [preserves pair present, replaceHead_alternatives, List.filter_map]
  rfl

private theorem pairedContinuations_after {pairs : List Pair} {update : Pair → Alt → T} (tag : Label)
    (preserves : ∀ pair ∈ pairs, pair.2.head = replaceHead (update pair) pair.1.head) :
    (pairedContinuations pairs update tag).map Prod.snd =
      (MergeHeads.contributors ((pairs.map Prod.snd).map Tree.head) tag).map Alternative.next := by
  rw [edited_contributors tag preserves]
  simp only [pairedContinuations, List.map_flatMap, List.map_map]
  rfl

private theorem receive_under_merged_head {pairs : List Pair} {before : T} {other : Role}
    {first : Alt} {rest : List Alt}
    (nonempty : pairs ≠ []) (different : other ≠ peer)
    (view : Tree.observes before (.choice .receive other first rest))
    (merged : MergeHeads Merged ((pairs.map Prod.fst).map Tree.head) (.choice .receive other first rest))
    (cuts : ∀ pair ∈ pairs, ReceiveContext Tree.observes peer label sorts pair.1 pair.2)
    (descend : ∀ branch ∈ first :: rest, ∀ children : List Pair,
      Merged (children.map Prod.fst) branch.next →
      (∀ child ∈ children, ReceiveContext Tree.observes peer label sorts child.1 child.2) →
      ∃ after, Merged (children.map Prod.snd) after ∧
        ReceiveContext Tree.observes peer label sorts branch.next after) :
    ∃ after, Merged (pairs.map Prod.snd) after ∧ ReceiveContext Tree.observes peer label sorts before after := by
  classical
  obtain ⟨unique, shapes, covers, _, branches⟩ := merged
  have shape (pair : Pair) (present : pair ∈ pairs) :
      ∃ first rest, pair.1.head = .choice .receive other first rest ∧
        ((first :: rest).map Alternative.label).Nodup := by
    exact shapes _ (List.mem_map_of_mem (f := Tree.head) (List.mem_map_of_mem (f := fun p : Pair => p.1) present))
  have chooseUpdate (pair : Pair) (present : pair ∈ pairs) :
      ∃ update : Alt → T, pair.2.head = replaceHead update pair.1.head ∧
        ∀ alt ∈ pair.1.head.alternatives, ReceiveContext Tree.observes peer label sorts alt.next (update alt) := by
    obtain ⟨first, rest, seen, _⟩ := shape pair present
    obtain ⟨update, visible, remains⟩ := (cuts pair present).earlier_head _ _ _ _
      Tree.observes_functional different.symm seen
    rw [seen]
    exact ⟨update, visible, remains⟩
  let update (pair : Pair) : Alt → T :=
    if present : pair ∈ pairs then (chooseUpdate pair present).choose else Alternative.next
  have preserves (pair : Pair) (present : pair ∈ pairs) : pair.2.head = replaceHead (update pair) pair.1.head := by
    simpa only [update, dite_eq_left present] using (chooseUpdate pair present).choose_spec.1
  have advance (branch : Alt) (present : branch ∈ first :: rest) :
      ∃ after, Merged ((pairedContinuations pairs update branch.label).map Prod.snd) after ∧
        ReceiveContext Tree.observes peer label sorts branch.next after := by
    apply descend branch present (pairedContinuations pairs update branch.label)
    · rw [pairedContinuations_before]
      exact (branches branch present).2.2
    · intro child member
      obtain ⟨pair, present, causes⟩ := List.mem_flatMap.mp member
      obtain ⟨alt, filtered, rfl⟩ := List.mem_map.mp causes
      have remains := (chooseUpdate pair present).choose_spec.2 _ ((List.mem_filter.mp filtered).1)
      simpa only [update, dite_eq_left present] using remains
  let result (branch : Alt) : T :=
    if present : branch ∈ first :: rest then (advance branch present).choose else branch.next
  let head : H := replaceHead result (.choice .receive other first rest)
  have headAfter : MergeHeads Merged ((pairs.map Prod.snd).map Tree.head) head := by
    change MergeHeads Merged _ (.choice .receive other (replaceNext result first) (rest.map (replaceNext result)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ((replaceHead result (.choice .receive other first rest)).alternatives.map Alternative.label).Nodup
      rw [replaceHead_labels]
      exact unique
    · intro operand present
      obtain ⟨child, childIn, rfl⟩ := List.mem_map.mp present
      obtain ⟨pair, belongs, rfl⟩ := List.mem_map.mp childIn
      obtain ⟨first, rest, seen, distinct⟩ := shape pair belongs
      rw [preserves pair belongs, seen]
      exact ⟨_, _, rfl, by
        change ((replaceHead (update pair) (.choice .receive other first rest)).alternatives.map Alternative.label).Nodup
        rw [replaceHead_labels]
        exact distinct⟩
    · intro operand present alt offered
      obtain ⟨child, childIn, rfl⟩ := List.mem_map.mp present
      obtain ⟨pair, belongs, rfl⟩ := List.mem_map.mp childIn
      rw [preserves pair belongs, replaceHead_alternatives] at offered
      obtain ⟨original, available, rfl⟩ := List.mem_map.mp offered
      have comesFrom := List.mem_map_of_mem (f := Tree.head)
        (List.mem_map_of_mem (f := fun p : Pair => p.1) belongs)
      obtain ⟨branch, inOutput, same⟩ := covers _ comesFrom original available
      exact ⟨replaceNext result branch, List.mem_map_of_mem inOutput, same⟩
    · intro impossible
      cases impossible
    · intro branch present
      change branch ∈ (first :: rest).map (replaceNext result) at present
      obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp present
      obtain ⟨groupNotEmpty, payloads, _⟩ := branches original originalIn
      have sourceNonempty : pairedContinuations pairs update original.label ≠ [] := by
        intro empty
        have equality := pairedContinuations_before pairs update original.label
        rw [empty] at equality
        exact groupNotEmpty (List.map_eq_nil_iff.mp equality.symm)
      refine ⟨?_, ?_, ?_⟩
      · intro empty
        have equality := pairedContinuations_after (pairs := pairs) original.label preserves
        change MergeHeads.contributors ((pairs.map Prod.snd).map Tree.head) original.label = [] at empty
        rw [empty] at equality
        exact sourceNonempty (List.map_eq_nil_iff.mp equality)
      · intro alt member
        change alt ∈ MergeHeads.contributors ((pairs.map Prod.snd).map Tree.head) original.label at member
        rw [edited_contributors original.label preserves] at member
        obtain ⟨pair, belongs, available⟩ := List.mem_flatMap.mp member
        obtain ⟨source, filtered, rfl⟩ := List.mem_map.mp available
        have headIn := List.mem_map_of_mem (f := Tree.head)
          (List.mem_map_of_mem (f := fun p : Pair => p.1) belongs)
        have ⟨sourceIn, tagged⟩ := List.mem_filter.mp filtered
        exact payloads source (MergeHeads.mem_contributors_iff.mpr ⟨_, headIn, sourceIn, of_decide_eq_true tagged⟩)
      · change Merged ((MergeHeads.contributors ((pairs.map Prod.snd).map Tree.head) original.label).map Alternative.next)
          (result original)
        rw [← pairedContinuations_after (pairs := pairs) original.label preserves]
        simpa only [result, dite_eq_left originalIn] using (advance original originalIn).choose_spec.1
  refine ⟨Tree.graft head, FullMerge.of_head (fun empty => nonempty (List.map_eq_nil_iff.mp empty)) _
    (fun _ _ => rfl) (Tree.head_graft _) headAfter, ?_⟩
  apply ReceiveContext.earlier result different.symm view (Tree.head_graft _)
  intro branch member
  simpa only [result, dite_eq_left member] using (advance branch member).choose_spec.2

/-- Receiving the same message in each operand commutes with coinductive
full merge. Earlier receive menus keep their label union, and each
residual continuation merges exactly the original contributors. -/
theorem FullMerge.receiveContext {pairs : List Pair} {before : T}
    {accepted : Label → List SortName → Prop}
    (context : InputContext Tree.observes peer accepted before)
    (merged : Merged (pairs.map Prod.fst) before)
    (cuts : ∀ pair ∈ pairs, ReceiveContext Tree.observes peer label sorts pair.1 pair.2) :
    ∃ after, Merged (pairs.map Prod.snd) after ∧ ReceiveContext Tree.observes peer label sorts before after := by
  induction context generalizing pairs with
  | target view _ =>
    obtain ⟨nonempty, head⟩ := tree_merge_heads merged
    rw [view] at head
    exact receive_at_merged_head (fun empty => nonempty (by simp [empty])) view head cuts
  | earlier different view _ ih =>
    obtain ⟨nonempty, head⟩ := tree_merge_heads merged
    rw [view] at head
    exact receive_under_merged_head (fun empty => nonempty (by simp [empty])) different view head cuts ih

end Mpst.Scoped.Local.Async
