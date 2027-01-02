import Mpst.Scoped.Async.Association.Projection.DeterministicMerge
import Mpst.Scoped.Async.Association.Variance.SubtypingTransport

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (ListRelated PayloadSubsort)

variable {Role Label SortName A : Type} [DecidableEq Role]

local notation "T" => Tree Role Label SortName
local notation "Edit" => Label → List SortName → List SortName

/-- The zero-based position of the receive to change, or `none` once that
position has passed. Actions on other directional channels keep the index. -/
def receiveIndexAfter (peer : Role) (index : Option Nat) (direction : Direction) (other : Role) : Option Nat :=
  if direction = .receive ∧ other = peer then
    index.bind fun
      | 0 => none
      | n + 1 => some n
  else index

/-- At the target receive only, apply a label-dependent payload edit. -/
def receivePayloadAt (peer : Role) (edit : Edit) (index : Option Nat)
    (direction : Direction) (other : Role) : Edit :=
  if index = some 0 ∧ direction = .receive ∧ other = peer then edit else fun _ payload => payload

/-- Change the selected receive payload along each branch of the unfolding,
counting receives from the indicated peer. When its index is spent, the
rest of the tree is retained verbatim. -/
def Tree.editReceiveAt (peer : Role) (edit : Edit) : Option Nat → T → T
  | index, tree, [] =>
    match tree [] with
    | .end => .end
    | .choice direction other first rest =>
      let update (alt : Alternative Label SortName Nat) :=
        { alt with sorts := receivePayloadAt peer edit index direction other alt.label alt.sorts }
      .choice direction other (update first) (rest.map update)
  | index, tree, branch :: history =>
    match tree [] with
    | .end => tree (branch :: history)
    | .choice direction other _ _ =>
      Tree.editReceiveAt peer edit (receiveIndexAfter peer index direction other) (tree.child branch) history

@[simp] theorem Tree.editReceiveAt_none (peer : Role) (edit : Edit) (tree : T) :
    tree.editReceiveAt peer edit none = tree := by
  funext history
  induction history generalizing tree with
  | nil =>
    cases exposed : tree [] <;> simp [Tree.editReceiveAt, exposed, receivePayloadAt]
  | cons branch history ih =>
    cases exposed : tree [] <;> simp [Tree.editReceiveAt, exposed, receiveIndexAfter, ih, Tree.child]

private def editAlternative (peer : Role) (edit : Edit) (index : Option Nat)
    (direction : Direction) (other : Role) (alt : Alternative Label SortName T) :
    Alternative Label SortName T :=
  ⟨alt.label, receivePayloadAt peer edit index direction other alt.label alt.sorts,
    alt.next.editReceiveAt peer edit (receiveIndexAfter peer index direction other)⟩

/-- A tree edited at the indexed receive has the same head shape, with
each continuation using the remaining receive index. -/
theorem Tree.editReceiveAt_choice (peer : Role) (edit : Edit) (index : Option Nat)
    {tree : T} {direction : Direction} {other : Role}
    {first : Alternative Label SortName T} {rest : List (Alternative Label SortName T)}
    (seen : Tree.observes tree (.choice direction other first rest)) :
    let update (alt : Alternative Label SortName T) :=
      ⟨alt.label, receivePayloadAt peer edit index direction other alt.label alt.sorts,
        alt.next.editReceiveAt peer edit (receiveIndexAfter peer index direction other)⟩
    Tree.observes (tree.editReceiveAt peer edit index) (.choice direction other (update first) (rest.map update)) := by
  change tree.head = _ at seen
  cases original : tree [] with
  | «end» => simp [Tree.head, original, Head.map] at seen
  | choice d p rawFirst rawRest =>
    have same : Head.choice d p (rawFirst.map tree.child) (rawRest.map (Alternative.map tree.child)) =
        Head.choice direction other first rest := by
      simpa [Tree.head, original, Head.map] using seen
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Head.choice.inj same
    have continuations : (tree.editReceiveAt peer edit index).child =
        fun branch => (tree.child branch).editReceiveAt peer edit (receiveIndexAfter peer index d p) := by
      funext branch history
      simp [Tree.child, Tree.editReceiveAt, original]
    change (tree.editReceiveAt peer edit index).head = _
    simp [Tree.head, Tree.editReceiveAt, original, Head.map, continuations, Alternative.map,
      List.map_map, Function.comp_def]

theorem Tree.editReceiveAt_end (peer : Role) (edit : Edit) (index : Option Nat)
    {tree : T} (seen : Tree.observes tree .end) :
    Tree.observes (tree.editReceiveAt peer edit index) .end := by
  change tree.head = _ at seen
  cases original : tree [] with
  | «end» => simp [Tree.observes, Tree.head, Tree.editReceiveAt, original, Head.map]
  | choice => simp [Tree.head, Head.map, original] at seen

private theorem Includes.editReceiveAt {related changed : T → T → Prop}
    {first last : List (Alternative Label SortName T)}
    (same : Includes related first last) (peer : Role) (edit : Edit)
    (index : Option Nat) (direction : Direction) (other : Role)
    (lift : ∀ {a b}, related a b →
      changed (a.editReceiveAt peer edit (receiveIndexAfter peer index direction other))
        (b.editReceiveAt peer edit (receiveIndexAfter peer index direction other))) :
    Includes changed (first.map (editAlternative peer edit index direction other))
      (last.map (editAlternative peer edit index direction other)) := by
  intro alt present
  obtain ⟨source, offered, rfl⟩ := List.mem_map.mp present
  obtain ⟨target, found, label, payload, next⟩ := same source offered
  refine ⟨_, List.mem_map_of_mem found, label, ?_, lift next⟩
  simp only [editAlternative, label, payload]

/-- The same payload edit on both sides preserves half subtyping. The
compared heads have matching peers and payloads, so both make the same
edit and advance the receive index together. -/
theorem _root_.Mpst.Scoped.Local.HalfSub.editReceiveAt (peer : Role) (edit : Edit) (index : Option Nat)
    {first last : T} (below : HalfSub Tree.observes Tree.observes first last) :
    HalfSub Tree.observes Tree.observes (first.editReceiveAt peer edit index) (last.editReceiveAt peer edit index) := by
  let related (a b : T) :=
    ∃ index original target, HalfSub Tree.observes Tree.observes original target ∧
      a = original.editReceiveAt peer edit index ∧ b = target.editReceiveAt peer edit index
  apply HalfSub.coinduct Tree.observes Tree.observes related ?_ _ _ ⟨index, first, last, below, rfl, rfl⟩
  rintro a b ⟨index, source, target, below, rfl, rfl⟩
  obtain ⟨_, _, seenFirst, seenLast, heads⟩ := below.heads
  cases heads with
  | «end» => exact ⟨.end, .end, Tree.editReceiveAt_end peer edit index seenFirst, Tree.editReceiveAt_end peer edit index seenLast, .end⟩
  | send forward back =>
    exact ⟨_, _, Tree.editReceiveAt_choice peer edit index seenFirst, Tree.editReceiveAt_choice peer edit index seenLast,
      .send (Includes.editReceiveAt forward peer edit index _ _ (fun next => ⟨_, _, _, next, rfl, rfl⟩))
        (Includes.editReceiveAt back peer edit index _ _ (fun next => ⟨_, _, _, next, rfl, rfl⟩))⟩
  | receive back =>
    exact ⟨_, _, Tree.editReceiveAt_choice peer edit index seenFirst, Tree.editReceiveAt_choice peer edit index seenLast,
      .receive (Includes.editReceiveAt back peer edit index _ _ (fun next => ⟨_, _, _, next, rfl, rfl⟩))⟩

/-- Editing receive payloads preserves label determinism throughout the
tree. The available alternatives and their order stay the same. -/
theorem Tree.DistinctLabels.editReceiveAt (peer : Role) (edit : Edit) (index : Option Nat)
    {tree : T} (distinct : tree.DistinctLabels) : (tree.editReceiveAt peer edit index).DistinctLabels := by
  let related (tree : T) := ∃ (index : Option Nat) (source : T), source.DistinctLabels ∧ tree = source.editReceiveAt peer edit index
  apply Tree.DistinctLabels.coinduct related ?_ _ ⟨index, tree, distinct, rfl⟩
  rintro _ ⟨index, source, valid, rfl⟩
  generalize seen : source.head = head
  cases head with
  | «end» =>
    have ended : (source.editReceiveAt peer edit index).head = .end := Tree.editReceiveAt_end peer edit index seen
    simp [ended, Head.alternatives]
  | choice direction other first rest =>
    have changed : (source.editReceiveAt peer edit index).head = _ := Tree.editReceiveAt_choice peer edit index seen
    rw [changed]
    obtain ⟨labels, children⟩ := valid.heads (show source.observes _ from seen)
    refine ⟨?_, ?_⟩
    · simpa [Head.alternatives, List.map_map, Function.comp_def, editAlternative] using labels
    · intro alt present
      change alt ∈ (first :: rest).map (editAlternative peer edit index direction other) at present
      obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
      exact ⟨_, _, children original offered, rfl⟩

/-- Narrowing an indexed input's payload gives a structural supertype
of the original endpoint. Outputs keep their original payloads. -/
theorem Tree.editReceiveAt_supertype (subsort : SortName → SortName → Prop)
    (reflexive : ∀ sort, subsort sort sort) (peer : Role) (edit : Edit)
    (narrow : ∀ label payload, PayloadSubsort subsort (edit label payload) payload)
    (index : Option Nat) (tree : T) :
    SyncSubSubsort subsort Tree.observes Tree.observes tree (tree.editReceiveAt peer edit index) := by
  let related (a b : T) := ∃ index, b = a.editReceiveAt peer edit index
  apply SyncSubSubsort.coinduct subsort Tree.observes Tree.observes related ?_ _ _ ⟨index, rfl⟩
  rintro source _ ⟨index, rfl⟩
  generalize seen : source.head = head
  cases head with
  | «end» =>
    exact ⟨.end, .end, seen, Tree.editReceiveAt_end peer edit index seen, .end⟩
  | choice direction other first rest =>
    refine ⟨_, _, seen, Tree.editReceiveAt_choice peer edit index seen, ?_⟩
    cases direction with
    | send =>
      apply SyncSubsortHead.send
      intro alt present
      exact ⟨editAlternative peer edit index .send other alt, List.mem_map_of_mem present, rfl,
        by simp [editAlternative, receivePayloadAt]; exact ListRelated.refl reflexive _, ⟨_, rfl⟩⟩
    | receive =>
      apply SyncSubsortHead.receive
      intro alt present
      change alt ∈ (first :: rest).map (editAlternative peer edit index .receive other) at present
      obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
      refine ⟨original, offered, rfl, ?_, ⟨_, rfl⟩⟩
      simp only [editAlternative, receivePayloadAt]
      split
      · exact narrow _ _
      · exact ListRelated.refl reflexive _

/-- Use the sent payload for the selected label when the declared receive
accepts it. Other labels and incompatible branch declarations keep their
payloads, so the edit is a structural widening on the entire tree. -/
noncomputable def queuedReceivePayload (subsort : SortName → SortName → Prop)
    (label : Label) (actual : List SortName) : Edit := by
  classical
  exact fun name declared => if name = label ∧ PayloadSubsort subsort actual declared then actual else declared

theorem queuedReceivePayload_matched (subsort : SortName → SortName → Prop)
    {label : Label} {actual declared : List SortName} (allowed : PayloadSubsort subsort actual declared) :
    queuedReceivePayload subsort label actual label declared = actual := by
  simp [queuedReceivePayload, allowed]

theorem queuedReceivePayload_subsort (subsort : SortName → SortName → Prop)
    (reflexive : ∀ sort, subsort sort sort) (label : Label) (actual : List SortName) (name : Label) (declared : List SortName) :
    PayloadSubsort subsort (queuedReceivePayload subsort label actual name declared) declared := by
  unfold queuedReceivePayload
  split
  · rename_i permitted
    exact permitted.2
  · exact ListRelated.refl reflexive _

/-- Rebuild a hidden full merge after retaining and updating some operands.
A uniform receive edit of the old merge remains a common lower bound
whenever the edited original operands lie below the retained updates. -/
theorem _root_.Mpst.Scoped.Local.FullMerge.rebuild_after_receive_edit [DecidableEq Label]
    {originals updates : List T} {before : T}
    (merged : FullMerge Tree.observes originals before) (peer : Role) (edit : Edit) (index : Option Nat)
    (nonempty : updates ≠ []) (validUpdates : ∀ operand ∈ updates, Tree.DistinctLabels operand)
    (bounds : ∀ operand ∈ updates, ∃ original ∈ originals,
      HalfSub Tree.observes Tree.observes (original.editReceiveAt peer edit index) operand) :
    ∃ after, FullMerge Tree.observes updates after ∧
      HalfSub Tree.observes Tree.observes (before.editReceiveAt peer edit index) after ∧ after.DistinctLabels := by
  have valid := merged.distinct_trees.1.editReceiveAt peer edit index
  obtain ⟨result, full, below⟩ := FullMerge.trees_of_common nonempty valid validUpdates (by
    intro operand present
    obtain ⟨original, member, below⟩ := bounds operand present
    exact ((merged.lower member).editReceiveAt peer edit index).trans Tree.observes_functional below)
  exact ⟨result, full, below, full.distinct_trees.1⟩

end Mpst.Scoped.Local.Async
