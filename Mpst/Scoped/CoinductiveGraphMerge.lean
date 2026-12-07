import Mpst.Scoped.CoinductiveMerge
import Mpst.Scoped.GraphProjection
import Mpst.Scoped.AsyncRegularDecomposition
import Mpst.Scoped.AsyncRegularGraft

namespace Mpst.Scoped.Local

open Mpst.Scoped.Local.Async (Tree graph_bisimilar_unfolding)

variable {Role Label SortName : Type} [DecidableEq Label]

local notation "G" => Graph Role Label SortName
local notation "T" => Tree Role Label SortName

omit [DecidableEq Label] in
private theorem regular_tree_head {tree : T} {head : Head Role Label SortName T}
    (regular : tree.HasRegularPresentation) (observes : Tree.observes tree head) :
    (head.alternatives.map Alternative.label).Nodup ∧
    ∀ alt ∈ head.alternatives, alt.next.HasRegularPresentation := by
  obtain ⟨graph, state, valid, rfl⟩ := regular
  obtain rfl := Tree.observes_functional observes (Tree.head_ofHeads graph.head state)
  constructor
  · rw [Head.map_labels]
    exact valid state
  · intro alt present
    rw [Head.alternatives_map] at present
    obtain ⟨branch, _, rfl⟩ := List.mem_map.mp present
    exact ⟨graph, branch.next, valid, rfl⟩

/-- The tree observer admits a full merge of regular operands whenever they
share a deterministic half subtype. The lower bound may be a graph state. -/
theorem FullMerge.of_common_regular {Witness : Type} {observe : Observe Role Label SortName Witness}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    {operands : List T} {witness : Witness} (nonempty : operands ≠ [])
    (regular : ∀ operand ∈ operands, operand.HasRegularPresentation)
    (bounds : ∀ operand ∈ operands, HalfSub observe Tree.observes witness operand) :
    ∃ heads : List T → Head Role Label SortName (List T),
      (∀ inputs, ((heads inputs).alternatives.map Alternative.label).Nodup) ∧
      FullMerge Tree.observes operands (Tree.ofHeads heads operands) :=
  FullMerge.of_common Tree.observes_functional functional
    (fun tree valid => ⟨tree.head, rfl, regular_tree_head valid rfl⟩) unique
    Tree.ofHeads Tree.head_ofHeads nonempty regular bounds

variable [DecidableEq Role] [DecidableEq SortName]

/-- The executable merge denotes the coinductive full merge after unfolding
the input and output graphs. -/
theorem mergeFamily_fullMerge {first result : G} {rest : List G}
    (valid : ∀ operand ∈ first :: rest, operand.WellFormed)
    (computed : mergeFamily first rest = some result) :
    FullMerge Tree.observes ((first :: rest).map fun graph => Tree.ofHeads graph.head graph.start)
      (Tree.ofHeads result.head result.start) := by
  let unfold (graph : G) := Tree.ofHeads graph.head graph.start
  let operands := (first :: rest).map unfold
  obtain ⟨resultValid, meet⟩ := mergeFamily_correct valid computed
  have allRegular : ∀ operand ∈ operands, operand.HasRegularPresentation := by
    intro operand present
    change operand ∈ (first :: rest).map unfold at present
    obtain ⟨graph, member, rfl⟩ := List.mem_map.mp present
    exact ⟨graph, graph.start, valid graph member, rfl⟩
  have common : ∀ operand ∈ operands, HalfSub result.observe Tree.observes result.start operand := by
    intro operand present
    change operand ∈ (first :: rest).map unfold at present
    obtain ⟨graph, member, rfl⟩ := List.mem_map.mp present
    exact (meet.lower graph member).trans graph.observe_functional
      (graph_bisimilar_unfolding graph graph.start).half
  obtain ⟨heads, unique, hasMerged⟩ := FullMerge.of_common_regular result.observe_functional
    resultValid.observed_labels (operands := operands) (by simp [operands]) allRegular common
  let observe : Observe Role Label SortName (List T) := fun inputs head => heads inputs = head
  have functional : observe.Functional := fun {_ _ _} first second => first.symm.trans second
  have related : Bisimilar observe Tree.observes operands (Tree.ofHeads heads operands) :=
    Tree.ofHeads_bisimilar heads operands
  have left : HalfSub observe result.observe operands result.start := by
    apply meet.greatest functional
    · intro source head sees
      change heads source = head at sees
      exact sees ▸ unique source
    · intro graph present
      exact (related.half.trans Tree.observes_functional
        (hasMerged.lower (operand := unfold graph) (List.mem_map_of_mem present))).trans
        Tree.observes_functional (graph_bisimilar_unfolding graph graph.start).symm.half
  have right := hasMerged.greatest Tree.observes_functional result.observe_functional
    resultValid.observed_labels common
  exact hasMerged.of_equivalent Tree.observes_functional regular_tree_head
    ⟨result, result.start, resultValid, rfl⟩
    ((related.symm.half.trans functional left).trans
      result.observe_functional (graph_bisimilar_unfolding result result.start).half)
    ((graph_bisimilar_unfolding result result.start).symm.half.trans result.observe_functional right)

end Mpst.Scoped.Local


namespace Mpst.Scoped.Control.Graph

open Local (FullMerge)
open Local.Async (Tree graph_bisimilar_unfolding)

variable {Role Label SortName : Type} [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable {graph : Control.Graph (Channel Role) Label SortName} {role : Role}

/-- Every represented subset of the executable projection denotes the
journal's full merge of its independently projected components. -/
theorem IsSubsetMeet.coinductive_merge {endpoint : Local.Graph Role Label SortName} {target : endpoint.State}
    {key : BitVec graph.size}
    {components : {source : Fin graph.size // key.getLsb source = true} → Local.Graph Role Label SortName}
    (meet : graph.IsSubsetMeet (role := role) endpoint target key components) (valid : endpoint.WellFormed)
    {first : Local.Graph Role Label SortName} {rest : List (Local.Graph Role Label SortName)}
    (members : ∀ operand, operand ∈ first :: rest ↔ ∃ source, components source = operand) :
    FullMerge Tree.observes ((first :: rest).map fun graph => Tree.ofHeads graph.head graph.start)
      (Tree.ofHeads endpoint.head target) := by
  obtain ⟨merged, built, below, above⟩ := meet.agrees_with_fold valid members
  have allValid : ∀ operand ∈ first :: rest, operand.WellFormed := by
    intro operand member
    obtain ⟨source, rfl⟩ := (members operand).mp member
    exact (projectAt_menu_candidate (meet.projects source)).1
  have full := Local.mergeFamily_fullMerge allValid built
  have mergeTree := graph_bisimilar_unfolding merged merged.start
  have endpointTree := graph_bisimilar_unfolding endpoint target
  exact full.of_equivalent Tree.observes_functional Local.regular_tree_head
    ⟨endpoint, target, valid, rfl⟩
    ((mergeTree.symm.half.trans merged.observe_functional above).trans endpoint.observe_functional endpointTree.half)
    ((endpointTree.symm.half.trans endpoint.observe_functional below).trans merged.observe_functional mergeTree.half)

end Mpst.Scoped.Control.Graph
