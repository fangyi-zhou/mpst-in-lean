import Mpst.Scoped.Merge.RegularMerge

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type}

local notation "G" => Graph Role Label SortName

theorem Graph.WellFormed.observed_labels {graph : G} (wellFormed : graph.WellFormed)
    {state : graph.State} {head : Head Role Label SortName graph.State} (observed : graph.observe state head) :
    (head.alternatives.map Alternative.label).Nodup := by
  change graph.head state = head at observed
  exact observed ▸ wellFormed state

/-- The lower bound and greatestness properties for a nonempty merge family. -/
structure IsHalfMeetFamily (first : G) (rest : List G) (result : G) : Prop where
  lower : ∀ operand ∈ first :: rest, HalfSub result.observe operand.observe result.start operand.start
  greatest : ∀ {State : Type} {observe : Observe Role Label SortName State},
    observe.Functional →
    (∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup) →
    ∀ {state : State},
      (∀ operand ∈ first :: rest, HalfSub observe operand.observe state operand.start) →
      HalfSub observe result.observe state result.start

/-- Reordering or repeating an operand leaves the meet equivalent under half subtyping. -/
theorem IsHalfMeetFamily.same_members {first₁ first₂ result₁ result₂ : G}
    {rest₁ rest₂ : List G} (meet₁ : IsHalfMeetFamily first₁ rest₁ result₁)
    (meet₂ : IsHalfMeetFamily first₂ rest₂ result₂)
    (wellFormed₁ : result₁.WellFormed) (wellFormed₂ : result₂.WellFormed)
    (same : ∀ operand, operand ∈ first₁ :: rest₁ ↔ operand ∈ first₂ :: rest₂) :
    HalfSub result₁.observe result₂.observe result₁.start result₂.start ∧
    HalfSub result₂.observe result₁.observe result₂.start result₁.start :=
  ⟨meet₂.greatest result₁.observe_functional wellFormed₁.observed_labels
      (fun operand member => meet₁.lower operand ((same operand).mpr member)),
    meet₁.greatest result₂.observe_functional wellFormed₂.observed_labels
      (fun operand member => meet₂.lower operand ((same operand).mp member))⟩

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

/-- Merge the projections of all alternatives of a nonempty choice. -/
def mergeFamily (first : G) (rest : List G) : Option G :=
  match rest with
  | [] => some first
  | next :: rest => do
    let joined ← mergeGraphs first next
    mergeFamily joined rest

theorem mergeFamily_correct {first : G} {rest : List G} {result : G}
    (wellFormed : ∀ operand ∈ first :: rest, operand.WellFormed)
    (success : mergeFamily first rest = some result) :
    result.WellFormed ∧ IsHalfMeetFamily first rest result := by
  induction rest generalizing first with
  | nil =>
    change some first = some result at success
    have same := Option.some.inj success
    subst result
    constructor
    · exact wellFormed first (List.mem_cons_self)
    · constructor
      · intro operand member
        have same : operand = first := List.mem_singleton.mp member
        subst operand
        exact first.half_refl first.start
      · intro _ _ _ _ _ lower
        exact lower first List.mem_cons_self
  | cons next rest ih =>
    rw [mergeFamily] at success
    cases built : mergeGraphs first next with
    | none => simp [built] at success
    | some joined =>
      have joinedSuccess : mergeFamily joined rest = some result := by simpa [built] using success
      have firstValid := wellFormed first List.mem_cons_self
      have nextValid := wellFormed next (List.mem_cons_of_mem _ List.mem_cons_self)
      have joinedValid := mergeGraphs_wellFormed first next firstValid nextValid built
      have join := mergeGraphs_isHalfMeet nextValid built
      have extended : ∀ operand ∈ joined :: rest, operand.WellFormed := by
        intro operand member
        rcases List.mem_cons.mp member with rfl | later
        · exact joinedValid
        · exact wellFormed operand (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
      obtain ⟨valid, meet⟩ := ih extended joinedSuccess
      refine ⟨valid, ⟨?_, ?_⟩⟩
      · intro operand member
        have lower := meet.lower joined List.mem_cons_self
        rcases List.mem_cons.mp member with rfl | later
        · exact HalfSub.trans joined.observe_functional lower join.lowerLeft
        · rcases List.mem_cons.mp later with rfl | later
          · exact HalfSub.trans joined.observe_functional lower join.lowerRight
          · exact meet.lower operand (List.mem_cons_of_mem _ later)
      · intro _ _ functional unique _ bounds
        apply meet.greatest functional unique
        intro operand member
        rcases List.mem_cons.mp member with rfl | later
        · exact join.greatest functional unique (bounds first List.mem_cons_self)
            (bounds next (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact bounds operand (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))

/-- A common subtype witnesses that merging the entire family must succeed. -/
theorem mergeFamily_of_common {State : Type} {observe : Observe Role Label SortName State}
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    {state : State} {first : G} {rest : List G}
    (wellFormed : ∀ operand ∈ first :: rest, operand.WellFormed)
    (common : ∀ operand ∈ first :: rest, HalfSub observe operand.observe state operand.start) :
    (mergeFamily first rest).isSome := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih =>
    have firstBound := common first List.mem_cons_self
    have nextBound := common next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨joined, found⟩ := Option.isSome_iff_exists.mp
      (mergeGraphs_of_common first next functional unique firstBound nextBound)
    have firstValid := wellFormed first List.mem_cons_self
    have nextValid := wellFormed next (List.mem_cons_of_mem _ List.mem_cons_self)
    have join := mergeGraphs_isHalfMeet nextValid found
    have joinedValid := mergeGraphs_wellFormed first next firstValid nextValid found
    have wellFormed' : ∀ operand ∈ joined :: rest, operand.WellFormed := by
      intro operand member
      rcases List.mem_cons.mp member with rfl | later
      · exact joinedValid
      · exact wellFormed operand (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    have common' : ∀ operand ∈ joined :: rest, HalfSub observe operand.observe state operand.start := by
      intro operand member
      rcases List.mem_cons.mp member with rfl | later
      · exact join.greatest functional unique firstBound nextBound
      · exact common operand (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    simpa [mergeFamily, found] using ih wellFormed' common'

theorem mergeFamily_isSome_iff {first : G} {rest : List G}
    (wellFormed : ∀ operand ∈ first :: rest, operand.WellFormed) :
    (mergeFamily first rest).isSome ↔ ∃ bound : G, bound.WellFormed ∧
      ∀ operand ∈ first :: rest, HalfSub bound.observe operand.observe bound.start operand.start := by
  constructor
  · intro succeeds
    obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp succeeds
    obtain ⟨valid, meet⟩ := mergeFamily_correct wellFormed found
    exact ⟨result, valid, meet.lower⟩
  · rintro ⟨bound, valid, common⟩
    exact mergeFamily_of_common bound.observe_functional valid.observed_labels wellFormed common

section HeadFamilies

variable {A C : Type}

local notation "H" => Head Role Label SortName A

/-- Merge a nonempty family of menus, grouping the successors of each
label. The global projection worklist checks the grouped successors. -/
def mergeHeadFamily (combine : A → A → A) (first : H) (rest : List H) : Option H :=
  rest.foldlM (mergeHeads combine) first

@[simp] theorem mergeHeadFamily_nil (combine : A → A → A) (first : H) :
    mergeHeadFamily combine first [] = some first := rfl

@[simp] theorem mergeHeadFamily_cons (combine : A → A → A) (first next : H) (rest : List H) :
    mergeHeadFamily combine first (next :: rest) =
      (mergeHeads combine first next).bind (mergeHeadFamily combine · rest) := rfl

/-- The result covers every menu in the family and has distinct labels. -/
theorem mergeHeadFamily_lower (combine : A → A → A) {related : A → A → Prop}
    (copied : ∀ state, related state state)
    (joinedLeft : ∀ a b, related (combine a b) a) (joinedRight : ∀ a b, related (combine a b) b)
    (transitive : ∀ {a b c}, related a b → related b c → related a c)
    {first result : H} {rest : List H}
    (unique : ∀ menu ∈ first :: rest, (menu.alternatives.map Alternative.label).Nodup)
    (success : mergeHeadFamily combine first rest = some result) :
    (result.alternatives.map Alternative.label).Nodup ∧
    ∀ menu ∈ first :: rest, Head.Half related result menu := by
  induction rest generalizing first with
  | nil =>
    have same := Option.some.inj success
    subst result
    exact ⟨unique first List.mem_cons_self, fun menu member =>
      (List.mem_singleton.mp member).symm ▸ Head.Half.refl (fun alt _ => copied alt.next)⟩
  | cons next rest ih =>
    rw [mergeHeadFamily_cons, Option.bind_eq_some_iff] at success
    obtain ⟨joined, joinedFound, allFound⟩ := success
    have validFirst := unique first List.mem_cons_self
    have validNext := unique next (List.mem_cons_of_mem _ List.mem_cons_self)
    have validJoin := mergeHeads_distinct combine validFirst validNext joinedFound
    have ⟨left, right⟩ := mergeHeads_lower combine copied joinedLeft joinedRight validNext joinedFound
    have validExtended : ∀ menu ∈ joined :: rest, (menu.alternatives.map Alternative.label).Nodup := by
      intro menu member
      rcases List.mem_cons.mp member with rfl | prior
      · exact validJoin
      · exact unique _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ prior))
    obtain ⟨valid, below⟩ := ih validExtended allFound
    refine ⟨valid, ?_⟩
    intro menu member
    have belowJoin := below joined List.mem_cons_self
    rcases List.mem_cons.mp member with rfl | prior
    · exact belowJoin.trans left transitive
    · rcases List.mem_cons.mp prior with rfl | prior
      · exact belowJoin.trans right transitive
      · exact below _ (List.mem_cons_of_mem _ prior)

/-- A common deterministic witness guarantees the fold succeeds and is
below the resulting menu, including at every grouped successor. -/
theorem mergeHeadFamily_of_common (combine : A → A → A) {witness : Head Role Label SortName C}
    {related : C → A → Prop}
    (grouped : ∀ {x a b}, related x a → related x b → related x (combine a b))
    (uniqueWitness : (witness.alternatives.map Alternative.label).Nodup)
    {first : H} {rest : List H}
    (unique : ∀ menu ∈ first :: rest, (menu.alternatives.map Alternative.label).Nodup)
    (common : ∀ menu ∈ first :: rest, Head.Half related witness menu) :
    ∃ result, mergeHeadFamily combine first rest = some result ∧ Head.Half related witness result := by
  induction rest generalizing first with
  | nil => exact ⟨first, rfl, common first List.mem_cons_self⟩
  | cons next rest ih =>
    have firstBound := common first List.mem_cons_self
    have nextBound := common next (List.mem_cons_of_mem _ List.mem_cons_self)
    have firstValid := unique first List.mem_cons_self
    have nextValid := unique next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨joined, found⟩ := Option.isSome_iff_exists.mp
      (mergeHeads_of_common combine uniqueWitness firstBound nextBound)
    have joinedValid := mergeHeads_distinct combine firstValid nextValid found
    have joinedBound :=
      mergeHeads_greatest combine grouped uniqueWitness nextValid firstBound nextBound found
    have unique' : ∀ menu ∈ joined :: rest, (menu.alternatives.map Alternative.label).Nodup := by
      intro menu member
      rcases List.mem_cons.mp member with rfl | later
      · exact joinedValid
      · exact unique menu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    have common' : ∀ menu ∈ joined :: rest, Head.Half related witness menu := by
      intro menu member
      rcases List.mem_cons.mp member with rfl | later
      · exact joinedBound
      · exact common menu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    obtain ⟨result, computed, bound⟩ := ih unique' common'
    exact ⟨result, by rw [mergeHeadFamily_cons, found]; exact computed, bound⟩

theorem mergeHeadFamily_keeps_successors (combine : A → A → A) {valid : A → Prop}
    (join : ∀ {a b}, valid a → valid b → valid (combine a b))
    {first result : H} {rest : List H}
    (validInput : ∀ menu ∈ first :: rest, ∀ alt ∈ menu.alternatives, valid alt.next)
    (success : mergeHeadFamily combine first rest = some result) :
    ∀ alt ∈ result.alternatives, valid alt.next := by
  induction rest generalizing first with
  | nil =>
    have same := Option.some.inj success
    subst result
    exact validInput first List.mem_cons_self
  | cons next rest ih =>
    rw [mergeHeadFamily_cons, Option.bind_eq_some_iff] at success
    obtain ⟨joined, joinedFound, allFound⟩ := success
    have joinedValid := mergeHeads_keeps_successors combine join
      (validInput first List.mem_cons_self) (validInput next (List.mem_cons_of_mem _ List.mem_cons_self)) joinedFound
    apply ih _ allFound
    intro menu member
    rcases List.mem_cons.mp member with rfl | later
    · exact joinedValid
    · exact validInput menu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))

end HeadFamilies

end Mpst.Scoped.Local
