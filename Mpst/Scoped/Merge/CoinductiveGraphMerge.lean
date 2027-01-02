import Mpst.Scoped.Merge.CoinductiveMerge
import Mpst.Scoped.Projection.Graph
import Mpst.Scoped.Async.Subtyping.RegularDecomposition
import Mpst.Scoped.Async.Subtyping.RegularGraft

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

/-- A well-formed graph that meets the half-subtyping bounds denotes full merge
on the unfoldings of the operands. -/
theorem IsHalfMeetFamily.fullMerge {first result : G} {rest : List G}
    (meet : IsHalfMeetFamily first rest result) (resultValid : result.WellFormed)
    (valid : ∀ operand ∈ first :: rest, operand.WellFormed) :
    FullMerge Tree.observes ((first :: rest).map fun graph => Tree.ofHeads graph.head graph.start)
      (Tree.ofHeads result.head result.start) := by
  let unfold (graph : G) := Tree.ofHeads graph.head graph.start
  let operands := (first :: rest).map unfold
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

/-- The executable merge denotes the coinductive full merge after unfolding
the input and output graphs. -/
theorem mergeFamily_fullMerge [DecidableEq Role] [DecidableEq SortName] {first result : G} {rest : List G}
    (valid : ∀ operand ∈ first :: rest, operand.WellFormed)
    (computed : mergeFamily first rest = some result) :
    FullMerge Tree.observes ((first :: rest).map fun graph => Tree.ofHeads graph.head graph.start)
      (Tree.ofHeads result.head result.start) := by
  obtain ⟨resultValid, meet⟩ := mergeFamily_correct valid computed
  exact meet.fullMerge resultValid valid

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

private def subsetHead (graph : Control.Graph (Channel Role) Label SortName) (role : Role)
    (key : BitVec graph.size) : Local.Head Role Label SortName (BitVec graph.size) :=
  (graph.fullHead role key).getD .end

/-- The control state denotes a tree obtained by following the projection
solver's subset heads. A computed graph follows the same heads exactly. -/
def projectionTree (graph : Control.Graph (Channel Role) Label SortName) (role : Role)
    (state : Fin graph.size) : Tree Role Label SortName :=
  Tree.ofHeads (graph.subsetHead role) (BitVec.twoPow graph.size state.val)

theorem projectionTree_eq_unfolding {state : Fin graph.size} {endpoint : Local.Graph Role Label SortName}
    (projected : graph.projectAt role state = some endpoint) :
    graph.projectionTree role state = Tree.ofHeads endpoint.head endpoint.start := by
  obtain ⟨encode, root, agrees⟩ := projectAt_respects_heads projected
  rw [projectionTree, ← root]
  exact Tree.ofHeads_embed endpoint.head (graph.subsetHead role) encode
    (fun target => by simp [subsetHead, agrees target]) endpoint.start

/-- A frontier with one menu contributes precisely that head. Each edge
uses the independent projection tree of its successor. -/
theorem projectionTree_singleton_frontier {state : Fin graph.size}
    {head : Local.Head Role Label SortName (Fin graph.size)}
    (frontier : graph.ExposesFrontier role state [head]) :
    Tree.observes (graph.projectionTree role state) (head.map (graph.projectionTree role)) := by
  change (Tree.ofHeads (graph.subsetHead role) (BitVec.twoPow graph.size state.val)).head = _
  rw [Tree.head_ofHeads, subsetHead, fullHead_singleton_frontier graph role frontier]
  cases head <;> simp [Local.Head.map, projectionTree, List.map_map, Function.comp_def, Local.Alternative.map]

/-- For an invisible global choice, the computed endpoint is the coinductive
full merge of the independently computed endpoints of its immediate branches. -/
theorem projectAt_hidden_fullMerge {parent : Fin graph.size} {endpoint : Local.Graph Role Label SortName}
    (projected : graph.projectAt role parent = some endpoint)
    (hidden : ¬ (graph.head parent).involves role)
    (nonempty : (graph.head parent).alternatives ≠ []) :
    ∃ components : {alt // alt ∈ (graph.head parent).alternatives} → Local.Graph Role Label SortName,
      (∀ alt, graph.projectAt role alt.val.next = some (components alt)) ∧
      FullMerge Tree.observes ((graph.head parent).alternatives.attach.map fun alt =>
        Tree.ofHeads (components alt).head (components alt).start) (Tree.ofHeads endpoint.head endpoint.start) := by
  classical
  let AlternativeAt := {alt // alt ∈ (graph.head parent).alternatives}
  have existsChild (alt : AlternativeAt) :=
    projectAt_hidden_children projected hidden alt.property
  let components (alt : AlternativeAt) := (existsChild alt).choose
  have projects (alt : AlternativeAt) : graph.projectAt role alt.val.next = some (components alt) :=
    (existsChild alt).choose_spec.1
  let operands := (graph.head parent).alternatives.attach.map components
  have hasOperand : operands ≠ [] := by
    obtain ⟨alt, present⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.ne_nil_of_mem (List.mem_map_of_mem (f := components) (List.mem_attach _ ⟨alt, present⟩))
  refine ⟨components, projects, ?_⟩
  cases entries : operands with
  | nil => exact (hasOperand entries).elim
  | cons first rest =>
    have members (operand : Local.Graph Role Label SortName) :
        operand ∈ first :: rest ↔ ∃ alt : AlternativeAt, components alt = operand := by
      rw [← entries]
      change operand ∈ (graph.head parent).alternatives.attach.map components ↔ _
      rw [List.mem_map]
      exact ⟨fun ⟨alt, _, same⟩ => ⟨alt, same⟩,
        fun ⟨alt, same⟩ => ⟨alt, List.mem_attach _ alt, same⟩⟩
    have allValid (operand : Local.Graph Role Label SortName) (present : operand ∈ first :: rest) :
        operand.WellFormed := by
      obtain ⟨alt, rfl⟩ := (members operand).mp present
      exact (projectAt_menu_candidate (projects alt)).1
    have meet : Local.IsHalfMeetFamily first rest endpoint := by
      constructor
      · intro operand present
        obtain ⟨alt, rfl⟩ := (members operand).mp present
        exact (existsChild alt).choose_spec.2
      · intro _ _ functional unique _ common
        exact projectAt_hidden_greatest projected hidden nonempty projects functional unique
          (fun alt => common _ ((members _).mpr ⟨alt, rfl⟩))
    have full := meet.fullMerge (projectAt_menu_candidate projected).1 allValid
    rw [← entries] at full
    simpa only [operands, List.map_map, Function.comp_def] using full

end Mpst.Scoped.Control.Graph
