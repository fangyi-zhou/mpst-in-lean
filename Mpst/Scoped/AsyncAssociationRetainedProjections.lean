import Mpst.Scoped.AsyncAssociationDeterministicMerge
import Mpst.Scoped.AsyncAssociationReceiveProjection

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative FullMerge HalfSub Head Includes)
open Local.Async (Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "Alt" => Alternative Label SortName T

private def updated (pair : Alt × T) : Alt := pair.1.map (fun _ => pair.2)

/-- A projection of the retained menu together with the comparison of
each retained continuation to its original. -/
def RetainedProjections (role : Fin n) (queue : Q) (menu : List Alt)
    (after : B) (canDiscard : Bool) (transform : T → T := id) : Prop :=
  ∃ pairs : List (Alt × T),
    (pairs.map Prod.fst).Sublist menu ∧
    (canDiscard = false → pairs.map Prod.fst = menu) ∧
    MenuMatches (fun next endpoint => Projects Tree.observes role next queue endpoint) (pairs.map updated) after ∧
    ∀ pair ∈ pairs, pair.2.DistinctLabels ∧ HalfSub Tree.observes Tree.observes (transform pair.1.next) pair.2

theorem RetainedProjections.visible_from {role peer : Fin n} {queue : Q}
    {channel : Channel (Fin n)} {direction : Direction} {localFirst : Alt} {localRest : List Alt}
    {label : Label} {sorts : List SortName} {next : R} {rest : B} {endpoint : T} {menu : List Alt} {canDiscard : Bool}
    (visible : VisibleTo role (.ready channel) direction peer)
    {transform : T → T}
    (seen : Tree.observes endpoint (.choice direction peer (localFirst.map transform) (localRest.map (Alternative.map transform))))
    (order : (localFirst :: localRest).Perm menu)
    (valid : endpoint.DistinctLabels)
    (keepOutputs : direction = .send → canDiscard = false)
    (retained : RetainedProjections role queue menu (.cons label sorts next rest) canDiscard transform) :
    ∃ updatedType, Projects Tree.observes role (.branch (.ready channel) label sorts next rest) queue updatedType ∧
      HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels := by
  obtain ⟨pairs, subset, keeps, paired, bounds⟩ := retained
  cases pairs with
  | nil => cases paired
  | cons first tail =>
    let alts := (first :: tail).map updated
    let head := Head.choice direction peer (updated first) (tail.map updated)
    have labels : alts.map Alternative.label = ((first :: tail).map Prod.fst).map Alternative.label := by
      simp [alts, updated, Alternative.map, List.map_map, Function.comp_def]
    have unique : (alts.map Alternative.label).Nodup := by
      rw [labels]
      have offered := (valid.heads seen).1
      have originals : ((localFirst :: localRest).map Alternative.label).Nodup := by
        simpa [Head.alternatives, Alternative.map, List.map_map, Function.comp_def] using offered
      exact (subset.map Alternative.label).nodup ((order.map Alternative.label).nodup_iff.mp originals)
    have back : Includes (fun new old => HalfSub Tree.observes Tree.observes old new)
        alts ((localFirst :: localRest).map (Alternative.map transform)) := by
      intro alt present
      obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp present
      exact ⟨pair.1.map transform, List.mem_map_of_mem (order.mem_iff.mpr (subset.subset (List.mem_map_of_mem inPairs))),
        rfl, rfl, (bounds pair inPairs).2⟩
    have observes : Tree.observes (Tree.graft head) head := Tree.head_graft _
    refine ⟨Tree.graft head, Projects.of_head ?_ (Projects.ready_empty_of_menu paired) .branch
      (.readyActive visible observes (.refl _) paired), HalfSub.of_heads seen observes ?_,
      Tree.DistinctLabels.of_head observes unique ?_⟩
    · intro inactive
      have involved : role = channel.sender ∨ role = channel.receiver := by
        cases visible with
        | readySend sender => exact .inl sender
        | readyReceive receiver => exact .inr receiver
      cases (hasActingParticipant_of_participates (.ready involved)).symm.trans inactive
    · cases direction with
      | receive => exact .receive back
      | send =>
        refine .send ?_ back
        intro alt present
        change alt ∈ (localFirst :: localRest).map (Alternative.map transform) at present
        obtain ⟨before, original, rfl⟩ := List.mem_map.mp present
        have member := order.mem_iff.mp original
        rw [← keeps (keepOutputs rfl)] at member
        obtain ⟨pair, inPairs, same⟩ := List.mem_map.mp member
        subst before
        exact ⟨updated pair, List.mem_map_of_mem inPairs, rfl, rfl, (bounds pair inPairs).2⟩
    · intro alt present
      change alt ∈ alts at present
      obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp present
      exact (bounds pair inPairs).1

theorem RetainedProjections.hidden_from {role : Fin n} {queue : Q} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B} {endpoint : T} {menu : List Alt} {canDiscard : Bool}
    (sender : role ≠ channel.sender) (receiver : role ≠ channel.receiver)
    {transform : T → T}
    (rebuild : ∀ {operands : List T}, operands ≠ [] →
      (∀ operand ∈ operands, Tree.DistinctLabels operand) →
      (∀ operand ∈ operands, ∃ original ∈ menu.map Alternative.next,
        HalfSub Tree.observes Tree.observes (transform original) operand) →
      ∃ result, FullMerge Tree.observes operands result ∧ HalfSub Tree.observes Tree.observes endpoint result)
    (retained : RetainedProjections role queue menu (.cons label sorts first rest) canDiscard transform) :
    ∃ updatedType, Projects Tree.observes role (.branch (.ready channel) label sorts first rest) queue updatedType ∧
      HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels := by
  obtain ⟨pairs, subset, _, paired, bounds⟩ := retained
  cases pairs with
  | nil => cases paired
  | cons firstPair more =>
    have validOperands : ∀ operand ∈ ((firstPair :: more).map updated).map Alternative.next, Tree.DistinctLabels operand := by
      intro operand member
      obtain ⟨alt, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp present
      exact (bounds pair inPairs).1
    have lower : ∀ operand ∈ ((firstPair :: more).map updated).map Alternative.next,
        ∃ original ∈ menu.map Alternative.next, HalfSub Tree.observes Tree.observes (transform original) operand := by
      intro operand member
      obtain ⟨alt, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp present
      have old := subset.subset (List.mem_map_of_mem inPairs)
      exact ⟨pair.1.next, List.mem_map_of_mem old, (bounds pair inPairs).2⟩
    obtain ⟨result, merged, compared⟩ := rebuild (by simp) validOperands lower
    refine ⟨result, .of_head ?_ (Projects.ready_empty_of_menu paired) .branch (.readyHidden sender receiver paired merged),
      compared, merged.distinct_trees.1⟩
    intro inactive
    cases paired with
    | cons child _ =>
      exact merged.observes_end_of_member Tree.observes_functional List.mem_cons_self
        (child.heads.1 (hasActingParticipant_ready_first inactive))

theorem RetainedProjections.visible {role peer : Fin n} {queue : Q}
    {channel : Channel (Fin n)} {direction : Direction} {localFirst : Alt} {localRest : List Alt}
    {label : Label} {sorts : List SortName} {next : R} {rest : B} {endpoint : T} {menu : List Alt} {canDiscard : Bool}
    (visible : VisibleTo role (.ready channel) direction peer)
    (seen : Tree.observes endpoint (.choice direction peer localFirst localRest))
    (order : (localFirst :: localRest).Perm menu) (valid : endpoint.DistinctLabels)
    (keepOutputs : direction = .send → canDiscard = false)
    (retained : RetainedProjections role queue menu (.cons label sorts next rest) canDiscard) :
    ∃ updatedType, Projects Tree.observes role (.branch (.ready channel) label sorts next rest) queue updatedType ∧
      HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels :=
  retained.visible_from visible
    (by simpa only [Alternative.map_id, List.map_id, id_eq] using seen) order valid keepOutputs

theorem RetainedProjections.hidden {role : Fin n} {queue : Q} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B} {endpoint : T} {menu : List Alt} {canDiscard : Bool}
    (sender : role ≠ channel.sender) (receiver : role ≠ channel.receiver)
    (original : FullMerge Tree.observes (menu.map Alternative.next) endpoint)
    (retained : RetainedProjections role queue menu (.cons label sorts first rest) canDiscard) :
    ∃ updatedType, Projects Tree.observes role (.branch (.ready channel) label sorts first rest) queue updatedType ∧
      HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels :=
  retained.hidden_from sender receiver (fun nonempty valid bounds =>
    FullMerge.trees_of_common nonempty original.distinct_trees.1 valid (fun operand present => by
      obtain ⟨source, member, below⟩ := bounds operand present
      exact (original.lower member).trans Tree.observes_functional below))

theorem RetainedProjections.nil {role : Fin n} {queue : Q} {canDiscard : Bool} {transform : T → T} :
    RetainedProjections role queue [] .nil canDiscard transform :=
  ⟨[], .slnil, fun _ => rfl, .nil, by simp⟩

theorem RetainedProjections.keep {role : Fin n} {queue : Q} {menu : List Alt}
    {label : Label} {sorts : List SortName} {next : R} {rest : B}
    {old new : T} {canDiscard : Bool} {transform : T → T}
    (projects : Projects Tree.observes role next queue new) (valid : new.DistinctLabels)
    (below : HalfSub Tree.observes Tree.observes (transform old) new)
    (retained : RetainedProjections role queue menu rest canDiscard transform) :
    RetainedProjections role queue (⟨label, sorts, old⟩ :: menu) (.cons label sorts next rest) canDiscard transform := by
  obtain ⟨tail, subset, kept, restProjects, bounds⟩ := retained
  refine ⟨(_, new) :: tail, subset.cons_cons _, fun keep => ?_, .cons projects restProjects, ?_⟩
  · simp [kept keep]
  · intro pair present
    rcases List.mem_cons.mp present with rfl | inTail
    · exact ⟨valid, below⟩
    · exact bounds pair inTail

theorem RetainedProjections.discard {role : Fin n} {queue : Q} {menu : List Alt}
    {rest : B} {old : Alt} {transform : T → T}
    (retained : RetainedProjections role queue menu rest true transform) :
    RetainedProjections role queue (old :: menu) rest true transform := by
  obtain ⟨tail, subset, _, projects, bounds⟩ := retained
  exact ⟨tail, subset.cons _, Bool.noConfusion, projects, bounds⟩

end Mpst.Scoped.Async.Association
