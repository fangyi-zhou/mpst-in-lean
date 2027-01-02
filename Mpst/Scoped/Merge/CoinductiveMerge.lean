import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Local

variable {Role Label SortName State Result : Type} [DecidableEq Label]

local notation "Menu" => Head Role Label SortName State
local notation "Branch" => Alternative Label SortName State

/-- The alternatives at a label across all operand heads, in operand order. -/
def MergeHeads.contributors (heads : List Menu) (label : Label) : List Branch :=
  heads.flatMap (fun head => head.alternatives.filter (fun alt => decide (alt.label = label)))

open MergeHeads (contributors)

theorem MergeHeads.mem_contributors_iff {heads : List Menu} {label : Label} {alt : Branch} :
    alt ∈ contributors heads label ↔
      ∃ head ∈ heads, alt ∈ head.alternatives ∧ alt.label = label := by
  simp [contributors]

open MergeHeads (mem_contributors_iff)

/-- The head rule for full merge. Send menus agree on labels. Receive menus
take their union. Each resulting continuation merges the continuations of
all operands that offer its label. -/
def MergeHeads (mergeChildren : List State → Result → Prop) (heads : List Menu) :
    Head Role Label SortName Result → Prop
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

theorem MergeHeads.mono {left right : List State → Result → Prop} {heads : List Menu}
    {result : Head Role Label SortName Result}
    (merged : MergeHeads left heads result) (included : ∀ {inputs output}, left inputs output → right inputs output) :
    MergeHeads right heads result := by
  cases result with
  | «end» => exact merged
  | choice =>
    obtain ⟨unique, choices, covers, reflects, branches⟩ := merged
    exact ⟨unique, choices, covers, reflects, fun alt present =>
      let ⟨nonempty, sorts, next⟩ := branches alt present
      ⟨nonempty, sorts, included next⟩⟩

theorem MergeHeads.distinct_labels {merged : List State → Result → Prop} {heads : List Menu}
    {result : Head Role Label SortName Result} (merge : MergeHeads merged heads result) :
    (result.alternatives.map Alternative.label).Nodup := by
  cases result with
  | «end» => simp [Head.alternatives]
  | choice => exact merge.1

/-- A deterministic common lower bound supplies a merge head whose children
are the lists of all contributors to each retained alternative. -/
theorem MergeHeads.of_common {Witness : Type} {related : Witness → State → Prop}
    {first : Menu} {rest : List Menu} {witness : Head Role Label SortName Witness}
    (uniqueWitness : (witness.alternatives.map Alternative.label).Nodup)
    (unique : ∀ head ∈ first :: rest, (head.alternatives.map Alternative.label).Nodup)
    (bounds : ∀ head ∈ first :: rest, Head.Half related witness head) :
    ∃ result, MergeHeads (fun inputs group =>
      inputs = group ∧ ∃ child, ∀ input ∈ inputs, related child input) (first :: rest) result := by
  cases witness with
  | «end» =>
    refine ⟨.end, ?_⟩
    intro head present
    cases bounds head present
    rfl
  | choice direction peer chosen others =>
    let all := first :: rest
    let choices := chosen :: others
    have sameShape (head : Menu) (present : head ∈ all) :
        ∃ alt more, head = .choice direction peer alt more ∧
          ((alt :: more).map Alternative.label).Nodup := by
      have half := bounds head present
      cases half with
      | send => exact ⟨_, _, rfl, unique _ present⟩
      | receive => exact ⟨_, _, rfl, unique _ present⟩
    let group (alt : Alternative Label SortName Witness) : List State :=
      (contributors all alt.label).map Alternative.next
    let branch (alt : Alternative Label SortName Witness) : Alternative Label SortName (List State) :=
      alt.map (fun _ => group alt)
    let retained := choices.filter (fun alt => !(contributors all alt.label).isEmpty)
    have kept (alt : Alternative Label SortName Witness) :
        alt ∈ retained ↔ alt ∈ choices ∧ contributors all alt.label ≠ [] := by
      simp [retained]
    have covers (head : Menu) (present : head ∈ all) (alt : Branch) (offered : alt ∈ head.alternatives) :
        ∃ other ∈ retained, alt.label = other.label := by
      obtain ⟨other, found, label, _, _⟩ := (bounds head present).covers_alternatives alt offered
      have contributes := mem_contributors_iff.mpr ⟨head, present, offered, label⟩
      exact ⟨other, (kept other).mpr ⟨found, List.ne_nil_of_mem contributes⟩, label⟩
    obtain ⟨firstAlt, firstRest, firstShape, _⟩ := sameShape first List.mem_cons_self
    obtain ⟨included, present, _⟩ := covers first List.mem_cons_self firstAlt
      (by rw [firstShape]; exact List.mem_cons_self)
    cases found : retained with
    | nil => rw [found] at present; cases present
    | cons pick picks =>
      refine ⟨.choice direction peer (branch pick) (picks.map branch), ?_, sameShape, ?_, ?_, ?_⟩
      · have labels : (retained.map branch).map Alternative.label = retained.map Alternative.label := by
          simp [branch, Alternative.map, List.map_map, Function.comp_def]
        have filtered : retained.Sublist choices := List.filter_sublist
        have nodup := (filtered.map Alternative.label).nodup uniqueWitness
        rw [found] at labels nodup
        exact labels ▸ nodup
      · intro head inGroup alt offered
        obtain ⟨other, member, sameLabel⟩ := covers head inGroup alt offered
        refine ⟨branch other, ?_, sameLabel⟩
        rw [found] at member
        exact List.mem_map_of_mem (f := branch) member
      · intro send head present alt offered
        have mapped : alt ∈ retained.map branch := by simpa [found] using offered
        obtain ⟨original, member, rfl⟩ := List.mem_map.mp mapped
        have half := bounds head present
        rw [send] at half
        cases half with
        | send picks _ =>
          obtain ⟨matched, available, label, _, _⟩ := picks original ((kept _).mp member).1
          exact ⟨matched, available, label.symm⟩
      · intro alt present
        have mapped : alt ∈ retained.map branch := by simpa [found] using present
        obtain ⟨original, member, rfl⟩ := List.mem_map.mp mapped
        have ⟨inWitness, nonempty⟩ := (kept _).mp member
        have agrees (contributor : Branch) (contributes : contributor ∈ contributors all original.label) :
            contributor.sorts = original.sorts ∧ related original.next contributor.next := by
          obtain ⟨head, inGroup, offered, label⟩ := mem_contributors_iff.mp contributes
          obtain ⟨matching, inChoice, sameLabel, sorts, follows⟩ :=
            (bounds head inGroup).covers_alternatives contributor offered
          have same := Alternative.eq_of_label uniqueWitness inChoice inWitness (sameLabel.symm.trans label)
          exact same ▸ ⟨sorts, follows⟩
        refine ⟨nonempty, fun alt member => (agrees alt member).1, rfl, original.next, ?_⟩
        intro input belongs
        obtain ⟨contributor, contributes, rfl⟩ := List.mem_map.mp belongs
        exact (agrees contributor contributes).2

theorem MergeHeads.map_result {Target : Type} {merge : List State → Result → Prop}
    {lifted : List State → Target → Prop} {heads : List Menu} {result : Head Role Label SortName Result}
    (merged : MergeHeads merge heads result) (f : Result → Target)
    (lift : ∀ {inputs output}, merge inputs output → lifted inputs (f output)) :
    MergeHeads lifted heads (result.map f) := by
  cases result with
  | «end» => exact merged
  | choice direction peer first rest =>
    obtain ⟨unique, shapes, covers, reflects, branches⟩ := merged
    refine ⟨by
      change (((Head.choice direction peer first rest).map f).alternatives.map Alternative.label).Nodup
      rw [Head.map_labels]
      exact unique, shapes, ?_, ?_, ?_⟩
    · intro head present alt available
      obtain ⟨branch, offered, label⟩ := covers head present alt available
      exact ⟨branch.map f, List.mem_map_of_mem offered, label⟩
    · intro send head present alt available
      change alt ∈ (first :: rest).map (Alternative.map f) at available
      obtain ⟨branch, offered, rfl⟩ := List.mem_map.mp available
      exact reflects send head present branch offered
    · intro alt available
      change alt ∈ (first :: rest).map (Alternative.map f) at available
      obtain ⟨branch, offered, rfl⟩ := List.mem_map.mp available
      obtain ⟨nonempty, sorts, children⟩ := branches branch offered
      exact ⟨nonempty, sorts, lift children⟩

private theorem MergeHeads.replace_choice {Next : Type}
    {merged : List State → Result → Prop} {replacement : List State → Next → Prop}
    {rel : Result → Next → Prop} {heads : List Menu} {direction : Direction} {peer : Role}
    {first : Alternative Label SortName Result} {rest : List (Alternative Label SortName Result)}
    {other : Alternative Label SortName Next} {more : List (Alternative Label SortName Next)}
    (merge : MergeHeads merged heads (.choice direction peer first rest))
    (unique : ((other :: more).map Alternative.label).Nodup)
    (forward : Includes rel (first :: rest) (other :: more))
    (back : Includes (fun b a => rel a b) (other :: more) (first :: rest))
    (lift : ∀ {inputs a b}, merged inputs a → rel a b → replacement inputs b) :
    MergeHeads replacement heads (.choice direction peer other more) := by
  obtain ⟨_, shapes, covers, reflects, branches⟩ := merge
  refine ⟨unique, shapes, ?_, ?_, ?_⟩
  · intro head present source offered
    obtain ⟨old, seen, same⟩ := covers head present source offered
    obtain ⟨new, available, label, _, _⟩ := forward old seen
    exact ⟨new, available, same.trans label⟩
  · intro send head present new available
    obtain ⟨old, seen, label, _, _⟩ := back new available
    obtain ⟨alt, offered, same⟩ := reflects send head present old seen
    exact ⟨alt, offered, same.trans label.symm⟩
  · intro new available
    obtain ⟨old, seen, label, payload, next⟩ := back new available
    obtain ⟨nonempty, sorts, children⟩ := branches old seen
    rw [label]
    exact ⟨nonempty, fun alt present => (sorts alt present).trans payload.symm, lift children next⟩

private theorem MergeHeads.replace_result {Next : Type}
    {merged : List State → Result → Prop} {replacement : List State → Next → Prop}
    {rel : Result → Next → Prop} {heads : List Menu}
    {old : Head Role Label SortName Result} {new : Head Role Label SortName Next}
    (merge : MergeHeads merged heads old) (unique : (new.alternatives.map Alternative.label).Nodup)
    (forward : Head.Half rel old new) (back : Head.Half (fun b a => rel a b) new old)
    (lift : ∀ {inputs a b}, merged inputs a → rel a b → replacement inputs b) :
    MergeHeads replacement heads new := by
  cases forward with
  | «end» => exact merge
  | send forth backOffers => exact merge.replace_choice unique forth backOffers lift
  | receive toOld =>
    cases back with
    | receive toNew => exact merge.replace_choice unique toNew toOld lift

private theorem contributor_next_valid {valid : State → Prop} {heads : List Menu} {label : Label}
    (children : ∀ head ∈ heads, ∀ alt ∈ head.alternatives, valid alt.next)
    {next : State} (member : next ∈ (contributors heads label).map Alternative.next) : valid next := by
  obtain ⟨alt, belongs, rfl⟩ := List.mem_map.mp member
  obtain ⟨head, present, offered, _⟩ := mem_contributors_iff.mp belongs
  exact children head present alt offered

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

theorem FullMerge.of_head {observe : Observe Role Label SortName State}
    {operands : List State} {result : State} (nonempty : operands ≠ [])
    (headOf : State → Menu) {head : Menu}
    (observed : ∀ operand ∈ operands, observe operand (headOf operand)) (output : observe result head)
    (merged : MergeHeads (FullMerge observe) (operands.map headOf) head) :
    FullMerge observe operands result :=
  (FullMerge.eq_1 observe operands result).mpr ⟨nonempty, headOf, head, observed, output, merged⟩

theorem FullMerge.observes_end_of_member {observe : Observe Role Label SortName State}
    (functional : observe.Functional) {operands : List State} {result operand : State}
    (merged : FullMerge observe operands result) (member : operand ∈ operands)
    (ended : observe operand .end) : observe result .end := by
  obtain ⟨_, headOf, head, observed, visible, grouped⟩ := merged.heads
  cases head with
  | «end» => exact visible
  | choice =>
    obtain ⟨_, _, shape, _⟩ := grouped.2.1 _ (List.mem_map_of_mem member)
    rw [functional (observed operand member) ended] at shape
    cases shape

/-- Close a family with a deterministic common lower bound under full merge.
The observer must support unfolding a coalgebra on lists of operands, as an
observer on session trees does. The lower bound can use a different observer. -/
theorem FullMerge.of_common {Witness : Type}
    {observe : Observe Role Label SortName State} {compare : Observe Role Label SortName Witness}
    {valid : State → Prop}
    (operandFunctional : observe.Functional) (witnessFunctional : compare.Functional)
    (exposes : ∀ state, valid state → ∃ head, observe state head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (witnessLabels : ∀ {state head}, compare state head → (head.alternatives.map Alternative.label).Nodup)
    (unfolding : (List State → Head Role Label SortName (List State)) → List State → State)
    (unfolds : ∀ heads inputs, observe (unfolding heads inputs) ((heads inputs).map (unfolding heads)))
    {operands : List State} {witness : Witness}
    (nonempty : operands ≠ []) (allValid : ∀ operand ∈ operands, valid operand)
    (bounds : ∀ operand ∈ operands, HalfSub compare observe witness operand) :
    ∃ heads : List State → Head Role Label SortName (List State),
      (∀ inputs, ((heads inputs).alternatives.map Alternative.label).Nodup) ∧
      FullMerge observe operands (unfolding heads operands) := by
  classical
  let good (inputs : List State) : Prop :=
    inputs ≠ [] ∧ (∀ operand ∈ inputs, valid operand) ∧
      ∃ bound, ∀ operand ∈ inputs, HalfSub compare observe bound operand
  let headOf (input : State) : Menu :=
    if h : valid input then (exposes input h).choose else .end
  have headSpec (input : State) (h : valid input) : observe input (headOf input) ∧
      ((headOf input).alternatives.map Alternative.label).Nodup ∧
      ∀ alt ∈ (headOf input).alternatives, valid alt.next := by
    simpa [headOf, h] using (exposes input h).choose_spec
  have nextHead (inputs : List State) (h : good inputs) :
      ∃ result, MergeHeads (fun group output => group = output ∧ good output)
        (inputs.map headOf) result := by
    obtain ⟨nonempty, allValid, witness, bounds⟩ := h
    cases inputs with
    | nil => exact (nonempty rfl).elim
    | cons first rest =>
      obtain ⟨witnessHead, _, visible, _, _⟩ := (bounds first List.mem_cons_self).heads
      have unique : ∀ head ∈ (first :: rest).map headOf, (head.alternatives.map Alternative.label).Nodup := by
        intro head present
        obtain ⟨operand, available, rfl⟩ := List.mem_map.mp present
        exact (headSpec operand (allValid operand available)).2.1
      have lower : ∀ head ∈ (first :: rest).map headOf,
          Head.Half (HalfSub compare observe) witnessHead head := by
        intro head present
        obtain ⟨operand, available, rfl⟩ := List.mem_map.mp present
        obtain ⟨left, right, seesLeft, seesRight, le⟩ := (bounds operand available).heads
        rw [witnessFunctional seesLeft visible, operandFunctional seesRight
          (headSpec operand (allValid operand available)).1] at le
        exact le
      obtain ⟨result, merged⟩ := MergeHeads.of_common (witnessLabels visible) unique lower
      refine ⟨result, ?_⟩
      cases result with
      | «end» => exact merged
      | choice direction peer firstOut restOut =>
        obtain ⟨unique, shapes, covers, reflects, branches⟩ := merged
        refine ⟨unique, shapes, covers, reflects, ?_⟩
        intro alt present
        obtain ⟨nonempty, sorts, same, witness, lower⟩ := branches alt present
        refine ⟨nonempty, sorts, same, ?_, ?_, witness, same ▸ lower⟩
        · rw [← same]
          exact fun empty => nonempty (List.map_eq_nil_iff.mp empty)
        · rw [← same]
          intro child belongs
          apply contributor_next_valid (label := alt.label) ?_ belongs
          intro head present alt offered
          change head ∈ (first :: rest).map headOf at present
          obtain ⟨operand, available, rfl⟩ := List.mem_map.mp present
          exact (headSpec operand (allValid operand available)).2.2 alt offered
  let heads (inputs : List State) : Head Role Label SortName (List State) :=
    if h : good inputs then (nextHead inputs h).choose else .end
  let related (inputs : List State) (result : State) := good inputs ∧ result = unfolding heads inputs
  have uniqueHeads (inputs : List State) : ((heads inputs).alternatives.map Alternative.label).Nodup := by
    by_cases h : good inputs
    · simpa only [heads, dite_eq_left h] using (nextHead inputs h).choose_spec.distinct_labels
    · simp [heads, h, Head.alternatives]
  refine ⟨heads, uniqueHeads,
    FullMerge.coinduct observe related ?_ operands _ ⟨⟨nonempty, allValid, witness, bounds⟩, rfl⟩⟩
  rintro inputs _ ⟨h, rfl⟩
  have step : MergeHeads (fun group output => group = output ∧ good output) (inputs.map headOf) (heads inputs) := by
    simpa [heads, h] using (nextHead inputs h).choose_spec
  refine ⟨h.1, headOf, _, fun input present => (headSpec input (h.2.1 input present)).1, unfolds heads inputs,
    step.map_result (unfolding heads) ?_⟩
  rintro group output ⟨rfl, valid⟩
  exact ⟨valid, rfl⟩

omit [DecidableEq Label] in
private theorem Includes.and_of_labels {A B : Type} {p q : A → B → Prop}
    {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    (first : Includes p left right) (second : Includes q left right)
    (unique : (right.map Alternative.label).Nodup) :
    Includes (fun a b => p a b ∧ q a b) left right := by
  intro branch present
  obtain ⟨target, found, label, sorts, next⟩ := first branch present
  obtain ⟨other, offered, sameLabel, _, follows⟩ := second branch present
  have same := Alternative.eq_of_label unique offered found (sameLabel.symm.trans label)
  exact ⟨target, found, label, sorts, next, same ▸ follows⟩

/-- A deterministic, well-formed replacement that is mutually below a
full merge has the same full-merge derivation. -/
theorem FullMerge.of_equivalent {observe : Observe Role Label SortName State} {valid : State → Prop}
    (functional : observe.Functional)
    (wellFormed : ∀ {state head}, valid state → observe state head →
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {operands : List State} {old new : State} (merged : FullMerge observe operands old)
    (validNew : valid new) (forward : HalfSub observe observe old new) (back : HalfSub observe observe new old) :
    FullMerge observe operands new := by
  let related (inputs : List State) (output : State) := valid output ∧ ∃ original,
    FullMerge observe inputs original ∧ HalfSub observe observe original output ∧ HalfSub observe observe output original
  apply FullMerge.coinduct observe related ?_ operands new ⟨validNew, old, merged, forward, back⟩
  rintro inputs output ⟨validOut, original, merge, le, ge⟩
  obtain ⟨nonempty, headOf, oldHead, observesInputs, seesOld, grouped⟩ := merge.heads
  obtain ⟨left, right, seesLeft, seesRight, forward⟩ := le.heads
  obtain ⟨otherRight, otherLeft, seesOtherRight, seesOtherLeft, back⟩ := ge.heads
  rw [functional seesLeft seesOld] at forward
  rw [functional seesOtherLeft seesOld, functional seesOtherRight seesRight] at back
  have uniqueOld := grouped.distinct_labels
  obtain ⟨unique, children⟩ := wellFormed validOut seesRight
  let both (a b : State) := HalfSub observe observe a b ∧ HalfSub observe observe b a
  have forth : Head.Half both oldHead right := by
    have opposite := back.reverse_with forward unique
    cases forward with
    | «end» => exact .end
    | send offers receives =>
      cases opposite with
      | send alsoOffers alsoReceives =>
        exact .send (offers.and_of_labels alsoOffers unique) (receives.and_of_labels alsoReceives uniqueOld)
    | receive receives =>
      cases opposite with
      | receive alsoReceives => exact .receive (receives.and_of_labels alsoReceives uniqueOld)
  have strengthened := forth.with_target_invariant children
  refine ⟨nonempty, headOf, right, observesInputs, seesRight,
    grouped.replace_result unique strengthened (strengthened.reverse_with back uniqueOld) ?_⟩
  intro group a b mergedChild half
  exact ⟨half.1, a, mergedChild, half.2.1, half.2.2⟩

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

theorem Alternative.filter_label_eq_singleton {alts : List Branch} {alt : Branch}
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
        simpa [contributors, Head.alternatives] using Alternative.filter_label_eq_singleton unique present
      rw [same]
      exact ⟨by simp, by simp, ⟨rfl, children alt present⟩⟩

end Mpst.Scoped.Local
