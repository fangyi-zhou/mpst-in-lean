import Mpst.Scoped.RegularLocal
import Mpst.Scoped.FinitePruning

namespace Mpst.Scoped.Local

variable {Role Label SortName A B : Type}

/-- Unshared continuations retain their operand's state identity. A shared
label moves to a product state containing both continuations. -/
inductive MergeState (Left Right : Type) where
  | left (state : Left)
  | right (state : Right)
  | both (left : Left) (right : Right)
  deriving DecidableEq, Repr

private inductive Aligned (Label SortName Left Right : Type) where
  | left (alt : Alternative Label SortName Left)
  | right (alt : Alternative Label SortName Right)
  | both (left : Alternative Label SortName Left) (right : Alternative Label SortName Right)

private def Aligned.branch : Aligned Label SortName A B → Alternative Label SortName (MergeState A B)
  | .left alt => alt.map .left
  | .right alt => alt.map .right
  | .both a b => ⟨a.label, a.sorts, .both a.next b.next⟩

private def Aligned.acceptable [DecidableEq SortName] (direction : Direction) (allowed : A × B → Bool) :
    Aligned Label SortName A B → Bool
  | .both a b => decide (a.sorts = b.sorts) && allowed (a.next, b.next)
  | .left _ | .right _ => decide (direction = .receive)

section Labels

variable [DecidableEq Label]

private def byLabel (label : Label) (alts : List (Alternative Label SortName A)) :
    Option (Alternative Label SortName A) :=
  alts.find? (fun alt => decide (alt.label = label))

private theorem byLabel_some {label : Label} {alts : List (Alternative Label SortName A)}
    {alt : Alternative Label SortName A} (found : byLabel label alts = some alt) :
    alt ∈ alts ∧ alt.label = label :=
  ⟨List.mem_of_find?_eq_some found,
    of_decide_eq_true (List.find?_some (p := fun a : Alternative Label SortName A => decide (a.label = label)) found)⟩

private theorem byLabel_none {label : Label} {alts : List (Alternative Label SortName A)} :
    byLabel label alts = none ↔ ∀ alt ∈ alts, alt.label ≠ label := by
  simp [byLabel]

omit [DecidableEq Label] in
private theorem equal_of_label {alts : List (Alternative Label SortName A)} {a b : Alternative Label SortName A}
    (nodup : (alts.map Alternative.label).Nodup) (ha : a ∈ alts) (hb : b ∈ alts) (same : a.label = b.label) :
    a = b := by
  induction alts with
  | nil => cases ha
  | cons alt rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with rfl | tailA
    · rcases List.mem_cons.mp hb with rfl | tailB
      · rfl
      · exact (absent (same.symm ▸ List.mem_map_of_mem tailB)).elim
    · rcases List.mem_cons.mp hb with rfl | tailB
      · exact (absent (same ▸ List.mem_map_of_mem tailA)).elim
      · exact ih unique tailA tailB

private theorem byLabel_unique {alts : List (Alternative Label SortName A)} {alt : Alternative Label SortName A}
    (nodup : (alts.map Alternative.label).Nodup) (member : alt ∈ alts) :
    byLabel alt.label alts = some alt := by
  cases found : byLabel alt.label alts with
  | none => exact ((byLabel_none.mp found) alt member rfl).elim
  | some foundAlt =>
    obtain ⟨present, same⟩ := byLabel_some found
    exact congrArg some (equal_of_label nodup present member same)

private def alignOne (right : List (Alternative Label SortName B)) (left : Alternative Label SortName A) :
    Aligned Label SortName A B :=
  match byLabel left.label right with
  | none => .left left
  | some other => .both left other

private def align (left : List (Alternative Label SortName A)) (right : List (Alternative Label SortName B)) :
    List (Aligned Label SortName A B) :=
  left.map (alignOne right) ++ (right.filter (fun alt => (byLabel alt.label left).isNone)).map Aligned.right

private inductive Origin (left : List (Alternative Label SortName A)) (right : List (Alternative Label SortName B)) :
    Aligned Label SortName A B → Prop where
  | left : alt ∈ left → byLabel alt.label right = none → Origin left right (.left alt)
  | right : alt ∈ right → byLabel alt.label left = none → Origin left right (.right alt)
  | both : a ∈ left → b ∈ right → a.label = b.label → Origin left right (.both a b)

private theorem align_origin {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {entry : Aligned Label SortName A B} (member : entry ∈ align left right) : Origin left right entry := by
  rcases List.mem_append.mp member with leftEntry | rightEntry
  · obtain ⟨alt, present, rfl⟩ := List.mem_map.mp leftEntry
    unfold alignOne
    split
    · rename_i found
      exact .left present found
    · rename_i other found
      obtain ⟨otherPresent, same⟩ := byLabel_some found
      exact .both present otherPresent same.symm
  · obtain ⟨alt, filtered, rfl⟩ := List.mem_map.mp rightEntry
    obtain ⟨present, guarded⟩ := List.mem_filter.mp filtered
    exact .right present (Option.isNone_iff_eq_none.mp guarded)

private theorem align_left {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {alt : Alternative Label SortName A} (present : alt ∈ left) :
    alignOne right alt ∈ align left right :=
  List.mem_append_left _ (List.mem_map_of_mem present)

private theorem align_right {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {alt : Alternative Label SortName B} (unique : (right.map Alternative.label).Nodup)
    (present : alt ∈ right) :
    (match byLabel alt.label left with | none => Aligned.right alt | some other => .both other alt) ∈ align left right := by
  split
  · rename_i found
    apply List.mem_append_right
    apply List.mem_map_of_mem
    exact List.mem_filter.mpr ⟨present, Option.isNone_iff_eq_none.mpr found⟩
  · rename_i other found
    obtain ⟨otherPresent, same⟩ := byLabel_some found
    have chosen : alignOne right other = .both other alt := by
      simp [alignOne, same, byLabel_unique unique present]
    exact chosen ▸ align_left otherPresent

end Labels

section Solve

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable (left right : Graph Role Label SortName)

local notation "Pair" => (left.State × right.State)
local notation "Merged" => (MergeState left.State right.State)

private def pairCheck (allowed : Pair → Bool) (pair : Pair) : Bool :=
  match left.head pair.1, right.head pair.2 with
  | .end, .end => true
  | .choice dir peer first rest, .choice dir' peer' other more =>
    decide (dir = dir') && decide (peer = peer') &&
      (align (first :: rest) (other :: more)).all (Aligned.acceptable dir allowed)
  | _, _ => false

private def candidates : List Pair := left.states.flatMap fun a => right.states.map (a, ·)

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem mem_candidates (pair : Pair) : pair ∈ candidates left right :=
  List.mem_flatMap.mpr ⟨pair.1, left.allStates _, List.mem_map_of_mem (right.allStates pair.2)⟩

private def pairEq : DecidableEq Pair :=
  @instDecidableEqProd _ _ left.stateEq right.stateEq

private def live : List Pair :=
  @FinitePruning.stabilize _ (pairEq left right) (pairCheck left right) (candidates left right)

private theorem live_checked {pair : Pair} (survived : pair ∈ live left right) :
    pairCheck left right (@FinitePruning.member _ (pairEq left right) (live left right)) pair = true :=
  @FinitePruning.stabilize_passes _ (pairEq left right) _ _ _ survived

private theorem live_preserves (keep : Pair → Prop)
    (supports : ∀ (candidate : List Pair), (∀ p, keep p → p ∈ candidate) →
      ∀ p, keep p → pairCheck left right (@FinitePruning.member _ (pairEq left right) candidate) p = true)
    {pair : Pair} (witness : keep pair) : pair ∈ live left right :=
  @FinitePruning.stabilize_preserves _ (pairEq left right)
    _ keep supports _ (fun p _ => mem_candidates left right p) pair witness

private def pairHead (a : left.State) (b : right.State) : Head Role Label SortName Merged :=
  match left.head a, right.head b with
  | .choice dir peer first rest, .choice _ _ other more =>
    let rightAlts : List (Alternative Label SortName right.State) := other :: more
    .choice dir peer (alignOne rightAlts first).branch
      ((rest.map (alignOne rightAlts) ++
        (rightAlts.filter (fun alt => (byLabel (Alternative.label alt) (first :: rest)).isNone)).map Aligned.right).map Aligned.branch)
  | _, _ => .end

private def mergedHead : Merged → Head Role Label SortName Merged
  | .left a => (left.head a).map .left
  | .right b => (right.head b).map .right
  | .both a b => pairHead left right a b

private def resultGraph : Graph Role Label SortName where
  State := Merged
  states := (left.states.map MergeState.left ++ right.states.map MergeState.right) ++
    (candidates left right).map (fun (a, b) => .both a b)
  allStates := by
    intro state
    cases state with
    | left a => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (left.allStates a)))
    | right b => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (right.allStates b)))
    | both a b => exact List.mem_append_right _ (List.mem_map_of_mem (mem_candidates left right (a, b)))
  stateEq :=
    haveI := left.stateEq
    haveI := right.stateEq
    inferInstance
  start := .both left.start right.start
  head := mergedHead left right

/-- Compute the merge of two closed local graphs by eliminating incompatible
pairs of states. Unshared input alternatives keep the original continuations. -/
def mergeGraphs : Option (Graph Role Label SortName) :=
  letI := pairEq left right
  if (left.start, right.start) ∈ live left right then some (resultGraph left right) else none

end Solve

end Mpst.Scoped.Local
