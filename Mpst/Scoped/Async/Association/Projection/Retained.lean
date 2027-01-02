import Mpst.Scoped.Async.Association.Projection.DeterministicMerge
import Mpst.Scoped.Async.Association.Receive.Projection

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

def updateAlternative (pair : Alt × T) : Alt := pair.1.map (fun _ => pair.2)

/-- A projection of the retained menu with evidence for its retained and
removed alternatives. -/
def RetainedMenu (role : Fin n) (queue : Q) (menu : List Alt)
    (after : B) (canDiscard : Bool) (compare : Alt → T → Prop) (discarded : Alt → Prop) : Prop :=
  ∃ pairs : List (Alt × T),
    (pairs.map Prod.fst).Sublist menu ∧
    (canDiscard = false → pairs.map Prod.fst = menu) ∧
    MenuMatches (fun next endpoint => Projects Tree.observes role next queue endpoint) (pairs.map updateAlternative) after ∧
    (∀ pair ∈ pairs, compare pair.1 pair.2) ∧
    (∀ alt ∈ menu, alt ∉ pairs.map Prod.fst → discarded alt)

theorem RetainedMenu.nil {role : Fin n} {queue : Q} {canDiscard : Bool}
    {compare : Alt → T → Prop} {discarded : Alt → Prop} : RetainedMenu role queue [] .nil canDiscard compare discarded :=
  ⟨[], .slnil, fun _ => rfl, .nil, by simp, by simp⟩

theorem RetainedMenu.keep {role : Fin n} {queue : Q} {menu : List Alt} {rest : B} {canDiscard : Bool}
    {compare : Alt → T → Prop} {discarded : Alt → Prop} {label : Label} {sorts : List SortName} {next : R} {old new : T}
    (projects : Projects Tree.observes role next queue new) (compared : compare ⟨label, sorts, old⟩ new)
    (retained : RetainedMenu role queue menu rest canDiscard compare discarded) :
    RetainedMenu role queue (⟨label, sorts, old⟩ :: menu) (.cons label sorts next rest) canDiscard compare discarded := by
  obtain ⟨tail, subset, kept, restProjects, bounds, rejected⟩ := retained
  refine ⟨(_, new) :: tail, subset.cons_cons _, fun keep => ?_, .cons projects restProjects, ?_, ?_⟩
  · simp [kept keep]
  · intro pair present
    rcases List.mem_cons.mp present with rfl | inTail
    · exact compared
    · exact bounds pair inTail
  · intro alt available absent
    rcases List.mem_cons.mp available with rfl | inTail
    · exact (absent List.mem_cons_self).elim
    · exact rejected alt inTail (fun member => absent (List.mem_cons_of_mem _ member))

theorem RetainedMenu.discard {role : Fin n} {queue : Q} {menu : List Alt} {rest : B}
    {compare : Alt → T → Prop} {discarded : Alt → Prop} {old : Alt} (rejected : discarded old)
    (retained : RetainedMenu role queue menu rest true compare discarded) :
    RetainedMenu role queue (old :: menu) rest true compare discarded := by
  obtain ⟨tail, subset, _, projects, bounds, restRejected⟩ := retained
  refine ⟨tail, subset.cons _, Bool.noConfusion, projects, bounds, ?_⟩
  intro alt available absent
  rcases List.mem_cons.mp available with rfl | inTail
  · exact rejected
  · exact restRejected alt inTail absent

/-- Advance the selected branches in their global order and collect the
updated projections. Every removed alternative supplies its rejection proof. -/
theorem RetainedMenu.advance {role : Fin n} {queue updatedQueue : Q} {menu : List Alt} {before : B}
    {event : Event (Fin n) Label SortName} {canDiscard : Bool}
    {compare : Alt → T → Prop} {discarded : Alt → Prop} (keep : Alt → Prop)
    (paired : MenuMatches (fun next type => Projects Tree.observes role next queue type) menu before)
    (keepAll : canDiscard = false → ∀ alt ∈ menu, keep alt)
    (advanceChild : ∀ alt ∈ menu, keep alt → ∀ {child index}, At alt.label alt.sorts child index before →
      Projects Tree.observes role child queue alt.next →
      ∃ residual updated, StepWith accepts event child residual ∧
        Projects Tree.observes role residual updatedQueue updated ∧ compare alt updated)
    (rejectChild : ∀ alt ∈ menu, ¬ keep alt → discarded alt) :
    ∃ after, StepMenuWith accepts event canDiscard before after ∧
      RetainedMenu role updatedQueue menu after canDiscard compare discarded ∧
      ((∃ alt ∈ menu, keep alt) → after ≠ .nil) := by
  classical
  induction paired with
  | nil => exact ⟨.nil, .nil, RetainedMenu.nil, by simp⟩
  | @cons child target tail rest label sorts projected _ ih =>
    let first : Alt := ⟨label, sorts, target⟩
    obtain ⟨after, moved, retained, someKept⟩ := ih
      (fun all alt present => keepAll all alt (List.mem_cons_of_mem _ present))
      (fun alt present chosen {_ _} selected => advanceChild alt (List.mem_cons_of_mem _ present) chosen (.there selected))
      (fun alt present => rejectChild alt (List.mem_cons_of_mem _ present))
    by_cases chosen : keep first
    · obtain ⟨residual, updated, step, projects, cut⟩ := advanceChild first List.mem_cons_self chosen .here projected
      exact ⟨.cons label sorts residual after, .keep step moved, RetainedMenu.keep projects cut retained, by simp⟩
    · have canDrop : canDiscard = true := Bool.eq_true_of_ne_false fun all => chosen (keepAll all first List.mem_cons_self)
      subst canDiscard
      refine ⟨after, .discard moved, RetainedMenu.discard (rejectChild first List.mem_cons_self chosen) retained, ?_⟩
      rintro ⟨alt, present, kept⟩
      rcases List.mem_cons.mp present with rfl | inTail
      · exact (chosen kept).elim
      · exact someKept ⟨alt, inTail, kept⟩

/-- A projection of the retained menu together with the comparison of
each retained continuation to its original. -/
abbrev RetainedProjections (role : Fin n) (queue : Q) (menu : List Alt)
    (after : B) (canDiscard : Bool) (transform : T → T := id) : Prop :=
  RetainedMenu role queue menu after canDiscard
    (fun original updated => updated.DistinctLabels ∧ HalfSub Tree.observes Tree.observes (transform original.next) updated)
    (fun _ => True)

theorem Projects.of_visible_ready {role peer : Fin n} {direction : Direction} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B} {queue : Q}
    {localFirst : Alt} {localRest menu : List Alt} {endpoint : T}
    (visible : VisibleTo role (.ready channel) direction peer)
    (seen : Tree.observes endpoint (.choice direction peer localFirst localRest))
    (order : (localFirst :: localRest).Perm menu)
    (paired : MenuMatches (fun next type => Projects Tree.observes role next queue type) menu (.cons label sorts first rest)) :
    Projects Tree.observes role (.branch (.ready channel) label sorts first rest) queue endpoint := by
  refine .of_head ?_ (Projects.ready_empty_of_menu paired) .branch (.readyActive visible seen order paired)
  intro inactive
  have involved : role = channel.sender ∨ role = channel.receiver := by
    cases visible with
    | readySend sender => exact .inl sender
    | readyReceive receiver => exact .inr receiver
  cases (hasActingParticipant_of_participates (.ready involved)).symm.trans inactive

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
  obtain ⟨pairs, subset, keeps, paired, bounds, _⟩ := retained
  cases pairs with
  | nil => cases paired
  | cons first tail =>
    let alts := (first :: tail).map updateAlternative
    let head := Head.choice direction peer (updateAlternative first) (tail.map updateAlternative)
    have labels : alts.map Alternative.label = ((first :: tail).map Prod.fst).map Alternative.label := by
      simp [alts, updateAlternative, Alternative.map, List.map_map, Function.comp_def]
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
    refine ⟨Tree.graft head, Projects.of_visible_ready visible observes (.refl _) paired,
      HalfSub.of_heads seen observes ?_, Tree.DistinctLabels.of_head observes unique ?_⟩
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
        exact ⟨updateAlternative pair, List.mem_map_of_mem inPairs, rfl, rfl, (bounds pair inPairs).2⟩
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
  obtain ⟨pairs, subset, _, paired, bounds, _⟩ := retained
  cases pairs with
  | nil => cases paired
  | cons firstPair more =>
    have validOperands : ∀ operand ∈ ((firstPair :: more).map updateAlternative).map Alternative.next, Tree.DistinctLabels operand := by
      intro operand member
      obtain ⟨alt, present, rfl⟩ := List.mem_map.mp member
      obtain ⟨pair, inPairs, rfl⟩ := List.mem_map.mp present
      exact (bounds pair inPairs).1
    have lower : ∀ operand ∈ ((firstPair :: more).map updateAlternative).map Alternative.next,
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
    RetainedProjections role queue [] .nil canDiscard transform := RetainedMenu.nil

theorem RetainedProjections.keep {role : Fin n} {queue : Q} {menu : List Alt}
    {label : Label} {sorts : List SortName} {next : R} {rest : B}
    {old new : T} {canDiscard : Bool} {transform : T → T}
    (projects : Projects Tree.observes role next queue new) (valid : new.DistinctLabels)
    (below : HalfSub Tree.observes Tree.observes (transform old) new)
    (retained : RetainedProjections role queue menu rest canDiscard transform) :
    RetainedProjections role queue (⟨label, sorts, old⟩ :: menu) (.cons label sorts next rest) canDiscard transform :=
  RetainedMenu.keep projects ⟨valid, below⟩ retained

theorem RetainedProjections.discard {role : Fin n} {queue : Q} {menu : List Alt}
    {rest : B} {old : Alt} {transform : T → T}
    (retained : RetainedProjections role queue menu rest true transform) :
    RetainedProjections role queue (old :: menu) rest true transform :=
  RetainedMenu.discard trivial retained

end Mpst.Scoped.Async.Association
