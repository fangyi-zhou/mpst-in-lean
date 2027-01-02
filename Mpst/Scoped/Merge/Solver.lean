import Mpst.Scoped.Merge.RegularLocal
import Mpst.Scoped.Pruning.FinitePruning

namespace Mpst.Scoped.Local

variable {Role Label SortName A B C : Type}

/-- Unshared continuations retain their operand's state identity. A shared
label moves to a product state containing both continuations. -/
inductive MergeState (Left Right : Type) where
  | left (state : Left)
  | right (state : Right)
  | both (left : Left) (right : Right)
  deriving DecidableEq, Repr

namespace GraphMerge

inductive Aligned (Label SortName Left Right : Type) where
  | left (alt : Alternative Label SortName Left)
  | right (alt : Alternative Label SortName Right)
  | both (left : Alternative Label SortName Left) (right : Alternative Label SortName Right)

def Aligned.branch : Aligned Label SortName A B → Alternative Label SortName (MergeState A B)
  | .left alt => alt.map .left
  | .right alt => alt.map .right
  | .both a b => ⟨a.label, a.sorts, .both a.next b.next⟩

def Aligned.acceptable [DecidableEq SortName] (direction : Direction) (allowed : A × B → Bool) :
    Aligned Label SortName A B → Bool
  | .both a b => decide (a.sorts = b.sorts) && allowed (a.next, b.next)
  | .left _ | .right _ => decide (direction = .receive)

section Labels

variable [DecidableEq Label]

def byLabel (label : Label) (alts : List (Alternative Label SortName A)) :
    Option (Alternative Label SortName A) :=
  alts.find? (fun alt => decide (alt.label = label))

theorem byLabel_some {label : Label} {alts : List (Alternative Label SortName A)}
    {alt : Alternative Label SortName A} (found : byLabel label alts = some alt) :
    alt ∈ alts ∧ alt.label = label :=
  ⟨List.mem_of_find?_eq_some found,
    of_decide_eq_true (List.find?_some (p := fun a : Alternative Label SortName A => decide (a.label = label)) found)⟩

theorem byLabel_none {label : Label} {alts : List (Alternative Label SortName A)} :
    byLabel label alts = none ↔ ∀ alt ∈ alts, alt.label ≠ label := by
  simp [byLabel]

theorem byLabel_unique {alts : List (Alternative Label SortName A)} {alt : Alternative Label SortName A}
    (nodup : (alts.map Alternative.label).Nodup) (member : alt ∈ alts) :
    byLabel alt.label alts = some alt := by
  cases found : byLabel alt.label alts with
  | none => exact ((byLabel_none.mp found) alt member rfl).elim
  | some foundAlt =>
    obtain ⟨present, same⟩ := byLabel_some found
    exact congrArg some (Alternative.eq_of_label nodup present member same)

def alignOne (right : List (Alternative Label SortName B)) (left : Alternative Label SortName A) :
    Aligned Label SortName A B :=
  match byLabel left.label right with
  | none => .left left
  | some other => .both left other

def align (left : List (Alternative Label SortName A)) (right : List (Alternative Label SortName B)) :
    List (Aligned Label SortName A B) :=
  left.map (alignOne right) ++ (right.filter (fun alt => (byLabel alt.label left).isNone)).map Aligned.right

inductive Origin (left : List (Alternative Label SortName A)) (right : List (Alternative Label SortName B)) :
    Aligned Label SortName A B → Prop where
  | left : alt ∈ left → byLabel alt.label right = none → Origin left right (.left alt)
  | right : alt ∈ right → byLabel alt.label left = none → Origin left right (.right alt)
  | both : a ∈ left → b ∈ right → a.label = b.label → Origin left right (.both a b)

theorem align_origin {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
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

theorem align_left {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {alt : Alternative Label SortName A} (present : alt ∈ left) :
    alignOne right alt ∈ align left right :=
  List.mem_append_left _ (List.mem_map_of_mem present)

theorem align_right {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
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

def pairCheck (allowed : Pair → Bool) (pair : Pair) : Bool :=
  match left.head pair.1, right.head pair.2 with
  | .end, .end => true
  | .choice dir peer first rest, .choice dir' peer' other more =>
    decide (dir = dir') && decide (peer = peer') &&
      (align (first :: rest) (other :: more)).all (Aligned.acceptable dir allowed)
  | _, _ => false

def candidates : List Pair := left.states.flatMap fun a => right.states.map (a, ·)

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
theorem mem_candidates (pair : Pair) : pair ∈ candidates left right :=
  List.mem_flatMap.mpr ⟨pair.1, left.allStates _, List.mem_map_of_mem (right.allStates pair.2)⟩

def pairEq : DecidableEq Pair :=
  @instDecidableEqProd _ _ left.stateEq right.stateEq

def live : List Pair :=
  @FinitePruning.stabilize _ (pairEq left right) (pairCheck left right) (candidates left right)

theorem live_checked {pair : Pair} (survived : pair ∈ live left right) :
    pairCheck left right (@FinitePruning.member _ (pairEq left right) (live left right)) pair = true :=
  @FinitePruning.stabilize_passes _ (pairEq left right) _ _ _ survived

theorem live_preserves (keep : Pair → Prop)
    (supports : ∀ (candidate : List Pair), (∀ p, keep p → p ∈ candidate) →
      ∀ p, keep p → pairCheck left right (@FinitePruning.member _ (pairEq left right) candidate) p = true)
    {pair : Pair} (witness : keep pair) : pair ∈ live left right :=
  @FinitePruning.stabilize_preserves _ (pairEq left right)
    _ keep supports _ (fun p _ => mem_candidates left right p) pair witness

omit [DecidableEq Role] [DecidableEq SortName] in
def mergedChoice (dir : Direction) (peer : Role)
    (first : Alternative Label SortName A) (rest : List (Alternative Label SortName A))
    (rightAlts : List (Alternative Label SortName B)) : Head Role Label SortName (MergeState A B) :=
  .choice dir peer (alignOne rightAlts first).branch
    ((rest.map (alignOne rightAlts) ++
      (rightAlts.filter (fun alt => (byLabel (Alternative.label alt) (first :: rest)).isNone)).map Aligned.right).map Aligned.branch)

def collapseMergeState (combine : A → A → A) : MergeState A A → A
  | .left state | .right state => state
  | .both left right => combine left right

omit [DecidableEq Role] [DecidableEq SortName] in
theorem mergedChoice_alts (dir : Direction) (peer : Role) (first : Alternative Label SortName A)
    (rest : List (Alternative Label SortName A)) (rightAlts : List (Alternative Label SortName B)) :
    (mergedChoice dir peer first rest rightAlts).alternatives = (align (first :: rest) rightAlts).map Aligned.branch := by
  simp only [mergedChoice, Head.alternatives, align, List.map_cons, List.cons_append]

def pairHead (a : left.State) (b : right.State) : Head Role Label SortName Merged :=
  match left.head a, right.head b with
  | .choice dir peer first rest, .choice _ _ other more =>
    mergedChoice dir peer first rest (other :: more)
  | _, _ => .end

def mergedHead : Merged → Head Role Label SortName Merged
  | .left a => (left.head a).map .left
  | .right b => (right.head b).map .right
  | .both a b => pairHead left right a b

def resultGraph : Graph Role Label SortName where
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

end Solve

end GraphMerge

open GraphMerge

section Solve

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable (left right : Graph Role Label SortName)

/-- Merge visible menus and group the continuations of shared labels.
The caller must check that the grouped successor states can also be merged. -/
def mergeHeads (combine : A → A → A) :
    Head Role Label SortName A → Head Role Label SortName A → Option (Head Role Label SortName A)
  | .end, .end => some .end
  | .choice dir peer first rest, .choice dir' peer' other more =>
    if dir = dir' && peer = peer' &&
        (align (first :: rest) (other :: more)).all (Aligned.acceptable dir (fun _ => true)) then
      some ((mergedChoice dir peer first rest (other :: more)).map (collapseMergeState combine))
    else none
  | _, _ => none

/-- Compute the merge of two closed local graphs by eliminating incompatible
pairs of states. Unshared input alternatives keep the original continuations. -/
def mergeGraphs : Option (Graph Role Label SortName) :=
  letI := pairEq left right
  if (left.start, right.start) ∈ live left right then some (resultGraph left right) else none

end Solve

end Mpst.Scoped.Local
