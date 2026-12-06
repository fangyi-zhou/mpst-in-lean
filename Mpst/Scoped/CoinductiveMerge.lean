import Mpst.Scoped.HalfSubtyping

namespace Mpst.Scoped.Local

variable {Role Label SortName State : Type} [DecidableEq Label]

local notation "Menu" => Head Role Label SortName State
local notation "Branch" => Alternative Label SortName State

private def contributors (heads : List Menu) (label : Label) : List Branch :=
  heads.flatMap (fun head => head.alternatives.filter (fun alt => decide (alt.label = label)))

private theorem mem_contributors_iff {heads : List Menu} {label : Label} {alt : Branch} :
    alt ∈ contributors heads label ↔
      ∃ head ∈ heads, alt ∈ head.alternatives ∧ alt.label = label := by
  simp [contributors]

/-- The head rule for full merge. Send menus agree on labels. Receive menus
take their union. Each resulting continuation merges the continuations of
all operands that offer its label. -/
def MergeHeads (mergeChildren : List State → State → Prop) (heads : List Menu) : Menu → Prop
  | .end => ∀ head ∈ heads, head = .end
  | .choice direction peer first rest =>
    let offered := first :: rest
    (offered.map Alternative.label).Nodup ∧
    (∀ head ∈ heads, ∃ other more,
      head = .choice direction peer other more ∧ ((other :: more).map Alternative.label).Nodup) ∧
    (∀ head ∈ heads, ∀ alt ∈ head.alternatives, ∃ merged ∈ offered, alt.label = merged.label) ∧
    (direction = .send → ∀ head ∈ heads, ∀ merged ∈ offered,
      ∃ alt ∈ head.alternatives, alt.label = merged.label) ∧
    ∀ merged ∈ offered,
      let shared := contributors heads merged.label
      shared ≠ [] ∧
        (∀ alt ∈ shared, alt.sorts = merged.sorts) ∧
        mergeChildren (shared.map Alternative.next) merged.next

theorem MergeHeads.mono {left right : List State → State → Prop} {heads : List Menu} {result : Menu}
    (merged : MergeHeads left heads result) (included : ∀ {inputs output}, left inputs output → right inputs output) :
    MergeHeads right heads result := by
  cases result with
  | «end» => exact merged
  | choice =>
    obtain ⟨unique, choices, covers, reflects, branches⟩ := merged
    exact ⟨unique, choices, covers, reflects, fun alt present =>
      let ⟨nonempty, sorts, next⟩ := branches alt present
      ⟨nonempty, sorts, included next⟩⟩

/-- Coinductive full merge of a nonempty family of observed local types.
The observer can expose either recursive syntax or an arbitrary session tree. -/
def FullMerge (observe : Observe Role Label SortName State) (operands : List State) (result : State) : Prop :=
  operands ≠ [] ∧ ∃ (headOf : State → Menu) (head : Menu),
    (∀ operand ∈ operands, observe operand (headOf operand)) ∧ observe result head ∧
    MergeHeads (FullMerge observe) (operands.map headOf) head
coinductive_fixpoint monotonicity by
  intro left right included _ _
  rintro ⟨nonempty, headOf, head, inputs, output, merged⟩
  exact ⟨nonempty, headOf, head, inputs, output, merged.mono (fun next => included _ _ next)⟩

theorem FullMerge.heads {observe : Observe Role Label SortName State}
    {operands : List State} {result : State} (merged : FullMerge observe operands result) :
    operands ≠ [] ∧ ∃ (headOf : State → Menu) (head : Menu),
      (∀ operand ∈ operands, observe operand (headOf operand)) ∧ observe result head ∧
      MergeHeads (FullMerge observe) (operands.map headOf) head :=
  FullMerge.eq_1 observe operands result ▸ merged

/-- A full merge is a lower bound of every operand under half subtyping. -/
theorem FullMerge.lower {observe : Observe Role Label SortName State}
    {operands : List State} {result operand : State}
    (merged : FullMerge observe operands result) (member : operand ∈ operands) :
    HalfSub observe observe result operand := by
  let related : State → State → Prop := fun out input => ∃ inputs, input ∈ inputs ∧ FullMerge observe inputs out
  apply HalfSub.coinduct observe observe related ?_ result operand ⟨operands, member, merged⟩
  rintro out input ⟨inputs, inGroup, grouped⟩
  obtain ⟨_, headOf, resultHead, observed, resultSeen, aligned⟩ := grouped.heads
  let head := headOf input
  have headPresent : head ∈ inputs.map headOf := List.mem_map_of_mem inGroup
  refine ⟨resultHead, head, resultSeen, observed input inGroup, ?_⟩
  cases resultHead with
  | «end» =>
    have ended : head = .end := aligned head headPresent
    rw [ended]
    exact .end
  | choice direction peer first rest =>
    obtain ⟨_, choices, covers, reflects, branches⟩ := aligned
    obtain ⟨other, more, choice, _⟩ := choices head headPresent
    have back : Includes (fun a b => related b a) head.alternatives (first :: rest) := by
      intro alt present
      obtain ⟨matched, kept, labeled⟩ := covers head headPresent alt present
      obtain ⟨_, sorts, merged⟩ := branches matched kept
      have shared := mem_contributors_iff.mpr ⟨head, headPresent, present, labeled⟩
      exact ⟨matched, kept, labeled, sorts alt shared,
        ⟨_, List.mem_map_of_mem shared, merged⟩⟩
    rw [choice] at back ⊢
    cases direction with
    | receive => exact .receive back
    | send =>
      refine .send ?_ back
      intro alt present
      obtain ⟨matched, found, labeled⟩ := reflects rfl head headPresent alt present
      obtain ⟨_, sorts, merged⟩ := branches alt present
      have shared := mem_contributors_iff.mpr ⟨head, headPresent, found, labeled⟩
      rw [choice] at found
      exact ⟨matched, found, labeled.symm, (sorts matched shared).symm,
        ⟨_, List.mem_map_of_mem shared, merged⟩⟩

theorem FullMerge.greatest {Witness : Type} {observe : Observe Role Label SortName State}
    {compare : Observe Role Label SortName Witness}
    (operandFunctional : observe.Functional) (witnessFunctional : compare.Functional)
    (witnessLabels : ∀ {state head}, compare state head → (head.alternatives.map Alternative.label).Nodup)
    {operands : List State} {result : State} {witness : Witness}
    (merged : FullMerge observe operands result)
    (bounds : ∀ operand ∈ operands, HalfSub compare observe witness operand) :
    HalfSub compare observe witness result := by
  let related : Witness → State → Prop := fun witness result => ∃ operands,
    FullMerge observe operands result ∧ ∀ operand ∈ operands, HalfSub compare observe witness operand
  apply HalfSub.coinduct compare observe related ?_ witness result ⟨operands, merged, bounds⟩
  rintro witness result ⟨operands, grouped, bounds⟩
  obtain ⟨nonempty, headOf, output, observed, outputSeen, aligned⟩ := grouped.heads
  cases operands with
  | nil => exact (nonempty rfl).elim
  | cons first rest =>
    obtain ⟨witnessHead, firstHead, witnessSeen, firstSeen, firstBound⟩ :=
      (bounds first List.mem_cons_self).heads
    have firstPresent := List.mem_map_of_mem (f := headOf) (List.mem_cons_self (a := first) (l := rest))
    have firstEq := operandFunctional firstSeen (observed first List.mem_cons_self)
    subst firstHead
    have against : ∀ operand ∈ first :: rest,
        Head.Half (HalfSub compare observe) witnessHead (headOf operand) := by
      intro operand present
      obtain ⟨left, right, seenLeft, seenRight, half⟩ := (bounds operand present).heads
      rw [witnessFunctional seenLeft witnessSeen, operandFunctional seenRight (observed operand present)] at half
      exact half
    refine ⟨witnessHead, output, witnessSeen, outputSeen, ?_⟩
    cases output with
    | «end» =>
      have ended := aligned (headOf first) firstPresent
      rw [ended] at firstBound
      cases firstBound
      exact .end
    | choice direction peer firstOut restOut =>
      obtain ⟨_, choices, covers, _, branches⟩ := aligned
      obtain ⟨firstIn, restIn, firstChoice, _⟩ := choices (headOf first) firstPresent
      have nextBound (candidate : Alternative Label SortName Witness) (seen : candidate ∈ witnessHead.alternatives)
          (alt : Branch) (present : alt ∈ firstOut :: restOut) (labeled : candidate.label = alt.label) :
          related candidate.next alt.next := by
        obtain ⟨_, _, merged⟩ := branches alt present
        refine ⟨_, merged, ?_⟩
        intro next included
        obtain ⟨source, shared, rfl⟩ := List.mem_map.mp included
        obtain ⟨sourceHead, headPresent, available, label⟩ := mem_contributors_iff.mp shared
        obtain ⟨operand, inGroup, rfl⟩ := List.mem_map.mp headPresent
        obtain ⟨branch, witnessMember, sameLabel, _, continuing⟩ :=
          (against operand inGroup).covers_alternatives source available
        have sameBranch := Alternative.eq_of_label (witnessLabels witnessSeen) witnessMember seen
          (sameLabel.symm.trans (label.trans labeled.symm))
        exact sameBranch ▸ continuing
      have back : Includes (fun b a => related a b) (firstOut :: restOut) witnessHead.alternatives := by
        intro alt present
        obtain ⟨nonempty, sorts, _⟩ := branches alt present
        obtain ⟨source, member⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨head, headPresent, available, label⟩ := mem_contributors_iff.mp member
        obtain ⟨operand, inGroup, rfl⟩ := List.mem_map.mp headPresent
        obtain ⟨candidate, seen, sameLabel, sameSorts, _⟩ :=
          (against operand inGroup).covers_alternatives source available
        have labeled := sameLabel.symm.trans label
        exact ⟨candidate, seen, labeled.symm, (sorts source member).symm.trans sameSorts,
          nextBound candidate seen alt present labeled⟩
      rw [firstChoice] at firstBound
      cases firstBound with
      | receive => exact .receive back
      | send sends _ =>
        refine .send ?_ back
        intro candidate seen
        obtain ⟨source, available, label, sorts, _⟩ := sends candidate seen
        have sourceAvailable : source ∈ (headOf first).alternatives := by
          rw [firstChoice]
          exact available
        obtain ⟨alt, present, sourceLabel⟩ := covers (headOf first) firstPresent source sourceAvailable
        have shared := mem_contributors_iff.mpr ⟨headOf first, firstPresent, sourceAvailable, sourceLabel⟩
        have labeled := label.trans sourceLabel
        exact ⟨alt, present, labeled, sorts.trans ((branches alt present).2.1 source shared),
          nextBound candidate seen alt present labeled⟩

private theorem filter_label_eq_singleton {alts : List Branch} {alt : Branch}
    (unique : (alts.map Alternative.label).Nodup) (selected : alt ∈ alts) :
    alts.filter (fun entry => decide (entry.label = alt.label)) = [alt] := by
  induction alts with
  | nil => cases selected
  | cons first rest ih =>
    obtain ⟨fresh, uniqueRest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp selected with rfl | later
    · have noOther : rest.filter (fun entry => decide (entry.label = alt.label)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro entry member same
        exact fresh (by simpa [of_decide_eq_true same] using List.mem_map_of_mem (f := Alternative.label) member)
      simp [noOther]
    · have different : first.label ≠ alt.label := by
        intro same
        exact fresh (by simpa [← same] using List.mem_map_of_mem (f := Alternative.label) later)
      simp [different, ih uniqueRest later]

theorem FullMerge.singleton {observe : Observe Role Label SortName State} {valid : State → Prop}
    (exposes : ∀ state, valid state → ∃ head, observe state head ∧
      (head.alternatives.map Alternative.label).Nodup ∧
      ∀ alt ∈ head.alternatives, valid alt.next)
    {state : State} (wellFormed : valid state) : FullMerge observe [state] state := by
  let related : List State → State → Prop := fun inputs output => inputs = [output] ∧ valid output
  apply FullMerge.coinduct observe related ?_ [state] state ⟨rfl, wellFormed⟩
  rintro _ state ⟨rfl, validState⟩
  obtain ⟨head, visible, unique, children⟩ := exposes state validState
  refine ⟨by simp, fun _ => head, head, ?_, visible, ?_⟩
  · intro operand member
    obtain rfl := List.mem_singleton.mp member
    exact visible
  change MergeHeads related [head] head
  cases head with
  | «end» => simp [MergeHeads]
  | choice direction peer first rest =>
    refine ⟨unique, ?_, ?_, ?_, ?_⟩
    · intro head member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨first, rest, rfl, unique⟩
    · intro head member
      obtain rfl := List.mem_singleton.mp member
      exact fun alt present => ⟨alt, present, rfl⟩
    · intro _ head member
      obtain rfl := List.mem_singleton.mp member
      exact fun alt present => ⟨alt, present, rfl⟩
    · intro alt present
      have same : contributors [.choice direction peer first rest] alt.label = [alt] := by
        simpa [contributors, Head.alternatives] using filter_label_eq_singleton unique present
      rw [same]
      exact ⟨by simp, by simp, ⟨rfl, children alt present⟩⟩

end Mpst.Scoped.Local
