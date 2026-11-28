import Mpst.Scoped.RegularLocal
import Mpst.Scoped.FinitePruning

namespace Mpst.Scoped.Local

variable {Role Label SortName A B C : Type}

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

omit [DecidableEq Role] [DecidableEq SortName] in
private def mergedChoice (dir : Direction) (peer : Role)
    (first : Alternative Label SortName A) (rest : List (Alternative Label SortName A))
    (rightAlts : List (Alternative Label SortName B)) : Head Role Label SortName (MergeState A B) :=
  .choice dir peer (alignOne rightAlts first).branch
    ((rest.map (alignOne rightAlts) ++
      (rightAlts.filter (fun alt => (byLabel (Alternative.label alt) (first :: rest)).isNone)).map Aligned.right).map Aligned.branch)

/-- Merge visible menus and group the continuations of shared labels.
The caller must check that the grouped successor states can also be merged. -/
def mergeHeads (combine : A → A → A) :
    Head Role Label SortName A → Head Role Label SortName A → Option (Head Role Label SortName A)
  | .end, .end => some .end
  | .choice dir peer first rest, .choice dir' peer' other more =>
    if dir = dir' && peer = peer' &&
        (align (first :: rest) (other :: more)).all (Aligned.acceptable dir (fun _ => true)) then
      some ((mergedChoice dir peer first rest (other :: more)).map (fun
        | .left state | .right state => state
        | .both left right => combine left right))
    else none
  | _, _ => none

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem mergedChoice_alts (dir : Direction) (peer : Role) (first : Alternative Label SortName A)
    (rest : List (Alternative Label SortName A)) (rightAlts : List (Alternative Label SortName B)) :
    (mergedChoice dir peer first rest rightAlts).alternatives = (align (first :: rest) rightAlts).map Aligned.branch := by
  simp only [mergedChoice, Head.alternatives, align, List.map_cons, List.cons_append]

private def pairHead (a : left.State) (b : right.State) : Head Role Label SortName Merged :=
  match left.head a, right.head b with
  | .choice dir peer first rest, .choice _ _ other more =>
    mergedChoice dir peer first rest (other :: more)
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

omit [DecidableEq Role] in
private theorem accepts_common {direction : Direction}
    {a : List (Alternative Label SortName A)} {b : List (Alternative Label SortName B)}
    {witness : List (Alternative Label SortName C)} {relA : C → A → Prop} {relB : C → B → Prop}
    {allowed : A × B → Bool}
    (unique : (witness.map Alternative.label).Nodup)
    (inputsA : Includes (fun p x => relA x p) a witness)
    (inputsB : Includes (fun p x => relB x p) b witness)
    (outputsA : direction = .send → Includes relA witness a)
    (outputsB : direction = .send → Includes relB witness b)
    (permits : ∀ {x l r}, relA x l → relB x r → allowed (l, r) = true)
    {entry : Aligned Label SortName A B} (origin : Origin a b entry) :
    entry.acceptable direction allowed = true := by
  cases origin with
  | left present absent =>
    cases direction
    · obtain ⟨x, xPresent, labelEq, _, _⟩ := inputsA _ present
      obtain ⟨y, yPresent, labelEq', _, _⟩ := outputsB rfl x xPresent
      exact (byLabel_none.mp absent y yPresent (labelEq.trans labelEq').symm).elim
    · simp [Aligned.acceptable]
  | right present absent =>
    cases direction
    · obtain ⟨x, xPresent, labelEq, _, _⟩ := inputsB _ present
      obtain ⟨y, yPresent, labelEq', _, _⟩ := outputsA rfl x xPresent
      exact (byLabel_none.mp absent y yPresent (labelEq.trans labelEq').symm).elim
    · simp [Aligned.acceptable]
  | both leftPresent rightPresent same =>
    obtain ⟨x, xPresent, labelX, sortsX, relatesX⟩ := inputsA _ leftPresent
    obtain ⟨y, yPresent, labelY, sortsY, relatesY⟩ := inputsB _ rightPresent
    have equal := equal_of_label unique xPresent yPresent (labelX.symm.trans (same.trans labelY))
    subst y
    simp [Aligned.acceptable, sortsX.trans sortsY.symm, permits relatesX relatesY]

private def commonBound (observe : Observe Role Label SortName C) (pair : Pair) : Prop :=
  ∃ state, HalfSub observe left.observe state pair.1 ∧ HalfSub observe right.observe state pair.2

private theorem common_survives {observe : Observe Role Label SortName C}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    {pair : Pair} (common : commonBound left right observe pair) : pair ∈ live left right := by
  apply live_preserves left right (commonBound left right observe) ?_ common
  intro states included pair common
  obtain ⟨witnessState, leftBound, rightBound⟩ := common
  obtain ⟨witnessHead, leftHead, witnessExposes, leftExposes, relatesLeft⟩ := leftBound.heads
  obtain ⟨otherHead, rightHead, witnessExposes', rightExposes, relatesRight⟩ := rightBound.heads
  obtain rfl := functional witnessExposes witnessExposes'
  have distinct := unique witnessExposes
  have permits {x l r} (leftProof : HalfSub observe left.observe x l)
      (rightProof : HalfSub observe right.observe x r) :
      @FinitePruning.member _ (pairEq left right) states (l, r) = true :=
    (@FinitePruning.member_eq_true _ (pairEq left right) states (l, r)).mpr
      (included _ ⟨x, leftProof, rightProof⟩)
  change left.head pair.1 = leftHead at leftExposes
  change right.head pair.2 = rightHead at rightExposes
  cases relatesLeft with
  | «end» =>
    cases relatesRight
    simp [pairCheck, leftExposes, rightExposes]
  | send outputsA inputsA =>
    cases relatesRight with
    | send outputsB inputsB =>
      simp only [pairCheck, leftExposes, rightExposes, decide_true, Bool.true_and]
      exact List.all_eq_true.mpr (fun _ member =>
        accepts_common distinct inputsA inputsB (fun _ => outputsA) (fun _ => outputsB) permits (align_origin member))
  | receive inputsA =>
    cases relatesRight with
    | receive inputsB =>
      simp only [pairCheck, leftExposes, rightExposes, decide_true, Bool.true_and]
      exact List.all_eq_true.mpr (fun _ member =>
        accepts_common (direction := .receive) distinct inputsA inputsB (fun no => nomatch no) (fun no => nomatch no)
          permits (align_origin member))

/-- Any common half subtype with distinct offered labels forces the merge
algorithm to succeed. The witness need not have a finite presentation. -/
theorem mergeGraphs_of_common {observe : Observe Role Label SortName C}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    {state : C} (belowLeft : HalfSub observe left.observe state left.start)
    (belowRight : HalfSub observe right.observe state right.start) :
    (mergeGraphs left right).isSome := by
  have survives := common_survives left right functional unique
    (pair := (left.start, right.start)) ⟨state, belowLeft, belowRight⟩
  simp [mergeGraphs, survives]

private theorem solution_choices {a : left.State} {b : right.State}
    {dir dir' : Direction} {peer peer' : Role} {first : Alternative Label SortName left.State}
    {other : Alternative Label SortName right.State} {rest : List (Alternative Label SortName left.State)}
    {more : List (Alternative Label SortName right.State)}
    (observedLeft : left.head a = .choice dir peer first rest)
    (observedRight : right.head b = .choice dir' peer' other more) (survived : (a, b) ∈ live left right) :
    dir = dir' ∧ peer = peer' ∧
    ∀ alt ∈ align (first :: rest) (other :: more),
      alt.acceptable dir (@FinitePruning.member _ (pairEq left right) (live left right)) = true := by
  have checked := live_checked left right survived
  simp only [pairCheck, observedLeft, observedRight, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact ⟨checked.1.1, checked.1.2, checked.2⟩

end Solve

section Bounds

variable [DecidableEq Label] [DecidableEq SortName]

private inductive LeftState (allowed : A × B → Bool) : MergeState A B → A → Prop where
  | copy : LeftState allowed (.left a) a
  | pair : allowed (a, b) = true → LeftState allowed (.both a b) a

private inductive RightState (allowed : A × B → Bool) : MergeState A B → B → Prop where
  | copy : RightState allowed (.right b) b
  | pair : allowed (a, b) = true → RightState allowed (.both a b) b

private theorem covers_left {direction : Direction} {allowed : A × B → Bool}
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    (all : ∀ alt ∈ align first second, alt.acceptable direction allowed = true) :
    Includes (fun a next => LeftState allowed next a) first ((align first second).map Aligned.branch) := by
  intro alt belongs
  have member := align_left (right := second) belongs
  have check := all _ member
  cases found : byLabel alt.label second with
  | none =>
    simp only [alignOne, found] at member
    exact ⟨_, List.mem_map_of_mem member, rfl, rfl, .copy⟩
  | some _ =>
    simp only [alignOne, found] at member check
    exact ⟨_, List.mem_map_of_mem member, rfl, rfl, .pair (Bool.and_eq_true_iff.mp check).2⟩

private theorem covers_right {direction : Direction} {allowed : A × B → Bool}
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    (unique : (second.map Alternative.label).Nodup)
    (all : ∀ alt ∈ align first second, alt.acceptable direction allowed = true) :
    Includes (fun b next => RightState allowed next b) second ((align first second).map Aligned.branch) := by
  intro alt belongs
  have member := align_right (left := first) unique belongs
  split at member
  · exact ⟨_, List.mem_map_of_mem member, rfl, rfl, .copy⟩
  · rename_i other found
    have check := all _ member
    obtain ⟨sorts, passes⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨_, List.mem_map_of_mem member, (byLabel_some found).2.symm, (of_decide_eq_true sorts).symm,
      .pair passes⟩

private theorem reflects_left {allowed : A × B → Bool}
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    (all : ∀ alt ∈ align first second, alt.acceptable .send allowed = true) :
    Includes (LeftState allowed) ((align first second).map Aligned.branch) first := by
  intro alt belongs
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp belongs
  have check := all _ member
  cases align_origin member with
  | left | right => simp [Aligned.acceptable] at check
  | both present _ _ => exact ⟨_, present, rfl, rfl, .pair (Bool.and_eq_true_iff.mp check).2⟩

private theorem reflects_right {allowed : A × B → Bool}
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    (all : ∀ alt ∈ align first second, alt.acceptable .send allowed = true) :
    Includes (RightState allowed) ((align first second).map Aligned.branch) second := by
  intro alt belongs
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp belongs
  have check := all _ member
  cases align_origin member with
  | left | right => simp [Aligned.acceptable] at check
  | both _ present same =>
    obtain ⟨sorts, passes⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨_, present, same, of_decide_eq_true sorts, .pair passes⟩

end Bounds

private theorem Head.map_below {rel : B → A → Prop} (head : Head Role Label SortName A)
    (mapState : A → B) (bound : ∀ a, rel (mapState a) a) : Head.Half rel (head.map mapState) head := by
  cases head with
  | «end» => exact .end
  | choice direction _ first rest =>
    have cover : Includes (fun a b => rel b a) (first :: rest) ((first :: rest).map (Alternative.map mapState)) :=
      fun alt present => ⟨alt.map mapState, List.mem_map_of_mem present, rfl, rfl, bound alt.next⟩
    cases direction
    · apply Head.Half.send _ cover
      intro result member
      change result ∈ (first :: rest).map (Alternative.map mapState) at member
      obtain ⟨alt, present, rfl⟩ := List.mem_map.mp member
      exact ⟨alt, present, rfl, rfl, bound alt.next⟩
    · exact .receive cover

section Results

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable (left right : Graph Role Label SortName)

local notation "Pair" => (left.State × right.State)
local notation "Merged" => (MergeState left.State right.State)
local notation "Allowed" => (@FinitePruning.member _ (pairEq left right) (live left right))
local notation "Result" => (resultGraph left right)

private theorem alive_membership {pair : Pair} (valid : Allowed pair = true) : pair ∈ live left right :=
  (@FinitePruning.member_eq_true _ (pairEq left right) _ _).mp valid

private theorem below_left {state : Merged} {a : left.State} (valid : LeftState Allowed state a) :
    HalfSub (Result).observe left.observe state a := by
  apply HalfSub.coinduct _ _ (LeftState Allowed) ?_ state a valid
  intro actual original related
  refine ⟨(mergedHead left right actual), left.head original, rfl, rfl, ?_⟩
  cases related with
  | copy => exact Head.map_below _ MergeState.left (fun _ => .copy)
  | @pair _ b survives =>
    cases aHead : left.head original <;> cases bHead : right.head b
    · simp [mergedHead, pairHead, aHead, bHead]
      exact .end
    · have check := live_checked left right (alive_membership left right survives)
      simp [pairCheck, aHead, bHead] at check
    · have check := live_checked left right (alive_membership left right survives)
      simp [pairCheck, aHead, bHead] at check
    · obtain ⟨rfl, rfl, all⟩ := solution_choices left right aHead bHead (alive_membership left right survives)
      simp only [mergedHead, pairHead, aHead, bHead]
      rename_i direction peer first rest other more
      have cover : Includes (fun a s => LeftState Allowed s a) (first :: rest)
          ((mergedChoice direction peer first rest (other :: more)).alternatives) := by
        rw [mergedChoice_alts]
        exact covers_left all
      cases direction
      · apply Head.Half.send _ cover
        change Includes (LeftState Allowed) (mergedChoice .send peer first rest (other :: more)).alternatives _
        rw [mergedChoice_alts]
        exact reflects_left all
      · exact .receive cover

private theorem below_right (wellFormed : right.WellFormed) {state : Merged} {b : right.State}
    (valid : RightState Allowed state b) : HalfSub (Result).observe right.observe state b := by
  apply HalfSub.coinduct _ _ (RightState Allowed) ?_ state b valid
  intro actual original related
  refine ⟨(mergedHead left right actual), right.head original, rfl, rfl, ?_⟩
  cases related with
  | copy => exact Head.map_below _ MergeState.right (fun _ => .copy)
  | @pair a _ survives =>
    cases aHead : left.head a <;> cases bHead : right.head original
    · simp [mergedHead, pairHead, aHead, bHead]
      exact .end
    · have check := live_checked left right (alive_membership left right survives)
      simp [pairCheck, aHead, bHead] at check
    · have check := live_checked left right (alive_membership left right survives)
      simp [pairCheck, aHead, bHead] at check
    · have unique := wellFormed original
      rw [bHead] at unique
      obtain ⟨rfl, rfl, all⟩ := solution_choices left right aHead bHead (alive_membership left right survives)
      simp only [mergedHead, pairHead, aHead, bHead]
      rename_i direction peer first rest other more
      have cover : Includes (fun b s => RightState Allowed s b) (other :: more)
          ((mergedChoice direction peer first rest (other :: more)).alternatives) := by
        rw [mergedChoice_alts]
        exact covers_right unique all
      cases direction
      · apply Head.Half.send _ cover
        change Includes (RightState Allowed) (mergedChoice .send peer first rest (other :: more)).alternatives _
        rw [mergedChoice_alts]
        exact reflects_right all
      · exact .receive cover

private theorem success_data {result : Graph Role Label SortName}
    (success : mergeGraphs left right = some result) :
    result = Result ∧ (left.start, right.start) ∈ live left right := by
  letI := pairEq left right
  unfold mergeGraphs at success
  split at success
  · rename_i accepted
    exact ⟨(Option.some.inj success).symm, accepted⟩
  · cases success

/-- Successful merge is a common lower bound of its operands. -/
theorem mergeGraphs_lower_bounds (wellFormed : right.WellFormed) {result : Graph Role Label SortName}
    (success : mergeGraphs left right = some result) :
    HalfSub result.observe left.observe result.start left.start ∧
      HalfSub result.observe right.observe result.start right.start := by
  obtain ⟨rfl, survives⟩ := success_data left right success
  have valid : Allowed (left.start, right.start) = true :=
    (@FinitePruning.member_eq_true _ (pairEq left right) _ _).mpr survives
  exact ⟨below_left left right (.pair valid), below_right left right wellFormed (.pair valid)⟩

private inductive BelowMerge (relA : C → A → Prop) (relB : C → B → Prop) : C → MergeState A B → Prop where
  | left : relA x a → BelowMerge relA relB x (.left a)
  | right : relB x b → BelowMerge relA relB x (.right b)
  | both : relA x a → relB x b → BelowMerge relA relB x (.both a b)

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem common_covers_merge
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    {witness : List (Alternative Label SortName C)} {relA : C → A → Prop} {relB : C → B → Prop}
    (unique : (witness.map Alternative.label).Nodup)
    (inputsA : Includes (fun a x => relA x a) first witness)
    (inputsB : Includes (fun b x => relB x b) second witness) :
    Includes (fun merged x => BelowMerge relA relB x merged) ((align first second).map Aligned.branch) witness := by
  intro alt belongs
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp belongs
  cases align_origin member with
  | left present _ =>
    obtain ⟨x, xPresent, label, sorts, bound⟩ := inputsA _ present
    exact ⟨x, xPresent, label, sorts, .left bound⟩
  | right present _ =>
    obtain ⟨x, xPresent, label, sorts, bound⟩ := inputsB _ present
    exact ⟨x, xPresent, label, sorts, .right bound⟩
  | both aPresent bPresent same =>
    obtain ⟨x, xPresent, labelX, sortsX, boundX⟩ := inputsA _ aPresent
    obtain ⟨y, yPresent, labelY, _, boundY⟩ := inputsB _ bPresent
    have equal := equal_of_label unique xPresent yPresent (labelX.symm.trans (same.trans labelY))
    subst y
    exact ⟨x, xPresent, labelX, sortsX, .both boundX boundY⟩

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem common_outputs_in_merge
    {first : List (Alternative Label SortName A)} {second : List (Alternative Label SortName B)}
    {witness : List (Alternative Label SortName C)} {relA : C → A → Prop} {relB : C → B → Prop}
    (unique : (second.map Alternative.label).Nodup)
    (outputsA : Includes relA witness first)
    (outputsB : Includes relB witness second) :
    Includes (BelowMerge relA relB) witness ((align first second).map Aligned.branch) := by
  intro x present
  obtain ⟨a, aPresent, labelA, sortsA, relatesA⟩ := outputsA x present
  obtain ⟨b, bPresent, labelB, _, relatesB⟩ := outputsB x present
  have member : Aligned.both a b ∈ align first second := by
    have paired := align_left (right := second) aPresent
    have same : a.label = b.label := labelA.symm.trans labelB
    simpa only [alignOne, same, byLabel_unique unique bPresent] using paired
  exact ⟨_, List.mem_map_of_mem member, labelA, sortsA, .both relatesA relatesB⟩

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem Head.Half.map_right {implementation : Head Role Label SortName C}
    {specification : Head Role Label SortName A} {rel : C → A → Prop} {mapped : C → B → Prop}
    (related : Head.Half rel implementation specification) (f : A → B)
    (lift : ∀ {x a}, rel x a → mapped x (f a)) :
    Head.Half mapped implementation (specification.map f) := by
  have cover {x : List (Alternative Label SortName C)} {a : List (Alternative Label SortName A)}
      (bound : Includes (fun a x => rel x a) a x) :
      Includes (fun b x => mapped x b) (a.map (Alternative.map f)) x := by
    intro copied member
    obtain ⟨alt, originMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨chosen, found, label, sorts, bound⟩ := bound alt originMember
    exact ⟨chosen, found, label, sorts, lift bound⟩
  cases related with
  | «end» => exact .end
  | send outputs inputs =>
    apply Head.Half.send _ (cover inputs)
    intro alt present
    obtain ⟨chosen, found, label, sorts, bound⟩ := outputs alt present
    exact ⟨chosen.map f, List.mem_map_of_mem found, label, sorts, lift bound⟩
  | receive inputs => exact .receive (cover inputs)

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem above_common {observe : Observe Role Label SortName C}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    (rightWellFormed : right.WellFormed) {witness : C} {state : Merged}
    (bounds : BelowMerge (HalfSub observe left.observe) (HalfSub observe right.observe) witness state) :
    HalfSub observe (Result).observe witness state := by
  apply HalfSub.coinduct _ _
    (BelowMerge (HalfSub observe left.observe) (HalfSub observe right.observe)) ?_ witness state bounds
  intro source target related
  cases related with
  | left bound =>
    obtain ⟨first, last, firstView, lastView, related⟩ := bound.heads
    refine ⟨first, last.map .left, firstView, ?_, related.map_right MergeState.left (fun b => .left b)⟩
    change (left.head _).map _ = _
    rw [lastView]
  | right bound =>
    obtain ⟨first, last, firstView, lastView, related⟩ := bound.heads
    refine ⟨first, last.map .right, firstView, ?_, related.map_right MergeState.right (fun b => .right b)⟩
    change (right.head _).map _ = _
    rw [lastView]
  | @both a b boundA boundB =>
    obtain ⟨first, aHead, firstView, aView, aRelated⟩ := boundA.heads
    obtain ⟨first', bHead, firstView', bView, bRelated⟩ := boundB.heads
    obtain rfl := functional firstView firstView'
    have uniqueFirst := unique firstView
    have uniqueRight := rightWellFormed b
    change left.head a = aHead at aView
    change right.head b = bHead at bView
    rw [bView] at uniqueRight
    refine ⟨first, pairHead left right a b, firstView, rfl, ?_⟩
    cases aRelated with
    | «end» =>
      cases bRelated
      simpa only [pairHead, aView, bView] using (Head.Half.end (related := BelowMerge
        (HalfSub observe left.observe) (HalfSub observe right.observe)))
    | send outputsA inputsA =>
      cases bRelated with
      | send outputsB inputsB =>
        simp only [pairHead, aView, bView]
        exact .send (common_outputs_in_merge uniqueRight outputsA outputsB)
          (common_covers_merge uniqueFirst inputsA inputsB)
    | receive inputsA =>
      cases bRelated with
      | receive inputsB =>
        simp only [pairHead, aView, bView]
        exact .receive (common_covers_merge uniqueFirst inputsA inputsB)

/-- The computed bound is greatest among all common half subtypes with
distinct branch labels, including witnesses not given as finite graphs. -/
theorem mergeGraphs_greatest {observe : Observe Role Label SortName C}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    (rightWellFormed : right.WellFormed) {result : Graph Role Label SortName}
    (success : mergeGraphs left right = some result) {state : C}
    (belowLeft : HalfSub observe left.observe state left.start)
    (belowRight : HalfSub observe right.observe state right.start) :
    HalfSub observe result.observe state result.start := by
  obtain ⟨rfl, _⟩ := success_data left right success
  exact above_common left right functional unique rightWellFormed (.both belowLeft belowRight)

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem align_distinct {first : List (Alternative Label SortName A)}
    {second : List (Alternative Label SortName B)}
    (leftUnique : (first.map Alternative.label).Nodup) (rightUnique : (second.map Alternative.label).Nodup) :
    (((align first second).map Aligned.branch).map Alternative.label).Nodup := by
  let extra := second.filter (fun alt => (byLabel alt.label first).isNone)
  have labelsLeft : (fun alt : Alternative Label SortName A => (alignOne second alt).branch.label) =
      Alternative.label := by
    funext alt
    unfold alignOne
    split <;> rfl
  have labels : ((align first second).map Aligned.branch).map Alternative.label =
      first.map Alternative.label ++ extra.map Alternative.label := by
    simp only [align, List.map_append, List.map_map, Function.comp_def]
    rw [labelsLeft]
    rfl
  rw [labels, List.nodup_append]
  have filtered : extra.Sublist second := List.filter_sublist
  refine ⟨leftUnique, List.Nodup.sublist (filtered.map Alternative.label) rightUnique, ?_⟩
  intro a inLeft b inRight equal
  obtain ⟨leftAlt, present, label⟩ := List.mem_map.mp inLeft
  obtain ⟨rightAlt, extraMember, label'⟩ := List.mem_map.mp inRight
  have absent := Option.isNone_iff_eq_none.mp (List.mem_filter.mp extraMember).2
  exact byLabel_none.mp absent leftAlt present (label.trans (equal.trans label'.symm))

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem Head.map_labels (head : Head Role Label SortName A) (f : A → B) :
    ((head.map f).alternatives.map Alternative.label) = head.alternatives.map Alternative.label := by
  cases head with
  | «end» => rfl
  | choice _ _ _ _ =>
    simp only [Head.map, Head.alternatives, List.map_cons, List.map_map]
    rfl

/-- A successful merge of well-formed graphs preserves label uniqueness. -/
theorem mergeGraphs_wellFormed (leftWellFormed : left.WellFormed) (rightWellFormed : right.WellFormed)
    {result : Graph Role Label SortName} (success : mergeGraphs left right = some result) :
    result.WellFormed := by
  obtain ⟨rfl, _⟩ := success_data left right success
  intro state
  change (((mergedHead left right state).alternatives).map Alternative.label).Nodup
  cases state with
  | left a => simpa only [mergedHead, Head.map_labels] using leftWellFormed a
  | right b => simpa only [mergedHead, Head.map_labels] using rightWellFormed b
  | both a b =>
    have validA := leftWellFormed a
    have validB := rightWellFormed b
    cases aHead : left.head a <;> cases bHead : right.head b <;>
      simp only [mergedHead, pairHead, aHead, bHead]
    · exact List.nodup_nil
    · exact List.nodup_nil
    · exact List.nodup_nil
    · rw [mergedChoice_alts]
      rw [aHead] at validA
      rw [bHead] at validB
      exact align_distinct validA validB

end Results

/-- Semantic specification of a greatest lower bound under half subtyping. -/
structure IsHalfMeet (left right result : Graph Role Label SortName) : Prop where
  lowerLeft : HalfSub result.observe left.observe result.start left.start
  lowerRight : HalfSub result.observe right.observe result.start right.start
  greatest : ∀ {State : Type} {observe : Observe Role Label SortName State},
    observe.Functional →
    (∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup) →
    ∀ {state : State}, HalfSub observe left.observe state left.start →
      HalfSub observe right.observe state right.start → HalfSub observe result.observe state result.start

theorem mergeGraphs_isHalfMeet [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {left right result : Graph Role Label SortName} (rightWellFormed : right.WellFormed)
    (success : mergeGraphs left right = some result) : IsHalfMeet left right result := by
  obtain ⟨leftBound, rightBound⟩ := mergeGraphs_lower_bounds left right rightWellFormed success
  exact ⟨leftBound, rightBound, fun functional unique =>
    mergeGraphs_greatest left right functional unique rightWellFormed success⟩

theorem mergeGraphs_isSome_iff [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (left right : Graph Role Label SortName) (leftWellFormed : left.WellFormed) (rightWellFormed : right.WellFormed) :
    (mergeGraphs left right).isSome ↔ ∃ bound : Graph Role Label SortName, bound.WellFormed ∧
      HalfSub bound.observe left.observe bound.start left.start ∧
      HalfSub bound.observe right.observe bound.start right.start := by
  constructor
  · intro succeeds
    obtain ⟨result, success⟩ := Option.isSome_iff_exists.mp succeeds
    exact ⟨result, mergeGraphs_wellFormed left right leftWellFormed rightWellFormed success,
      mergeGraphs_lower_bounds left right rightWellFormed success⟩
  · rintro ⟨bound, wellFormed, leftProof, rightProof⟩
    exact mergeGraphs_of_common left right bound.observe_functional
      (fun {state head} observed =>
        show (head.alternatives.map Alternative.label).Nodup from
          (show bound.head state = head from observed) ▸ wellFormed state) leftProof rightProof

end Mpst.Scoped.Local
