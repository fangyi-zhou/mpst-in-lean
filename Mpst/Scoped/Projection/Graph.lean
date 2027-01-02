import Mpst.Scoped.Projection.Full

namespace Mpst.Scoped.Control.Graph

open Mpst.Scoped.Local (Alternative Bisimilar HalfSub Head Observe)

variable {Role Label SortName State : Type}
variable (graph : Graph (Channel Role) Label SortName) (role : Role)

local notation "S" => Fin graph.size
local notation "H" => Head Role Label SortName S
local notation "K" => BitVec graph.size
local notation "O" => Observe Role Label SortName State

/-- An endpoint candidate supplies a finite, deterministic head at every
related global control state and covers all menus that state contributes. -/
structure MenuCandidate (observe : O) (related : State → S → Prop) : Prop where
  ready : ∀ {localState source}, related localState source → graph.HeadReady role source
  exposes : ∀ {localState source}, related localState source →
    ∃ head, observe localState head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      ∀ {frontier}, graph.ExposesFrontier role source frontier →
        ∀ menu ∈ frontier, Head.Half related head menu

private def BoundsSubset (related : State → S → Prop) (state : State) (key : K) : Prop :=
  (∃ source, key.getLsb source = true) ∧ ∀ source, key.getLsb source = true → related state source

section Solve

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable {graph role}

private theorem MenuCandidate.subset_head {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {state : State} {key : K} (bound : graph.BoundsSubset related state key) :
    ∃ first last, observe state first ∧ (first.alternatives.map Alternative.label).Nodup ∧
      graph.fullHead role key = some last ∧ Head.Half (graph.BoundsSubset related) first last := by
  obtain ⟨source, belongs⟩ := bound.1
  obtain ⟨head, visible, unique, _⟩ := candidate.exposes (bound.2 source belongs)
  have covers : ∀ menu, graph.FrontierMenu role key menu → Head.Half related head menu := by
    rintro menu ⟨other, present, frontier, exposes, offered⟩
    obtain ⟨_, otherHead, _, all⟩ := candidate.exposes (bound.2 other present)
    obtain rfl := functional visible otherHead
    exact all exposes menu offered
  obtain ⟨result, found, covers⟩ := graph.fullHead_of_common role bound.1
    (fun source present => candidate.ready (bound.2 source present)) unique covers
  exact ⟨head, result, visible, unique, found,
    covers.with_target_invariant (graph.fullHead_successors_nonempty role found)⟩

private theorem menu_candidate_of_encoding {endpoint : Local.Graph Role Label SortName}
    {encode : endpoint.State → K}
    (heads : ∀ target, graph.fullHead role (encode target) = some ((endpoint.head target).map encode)) :
    endpoint.WellFormed ∧
      graph.MenuCandidate role endpoint.observe (fun state source => (encode state).getLsb source = true) := by
  have valid : endpoint.WellFormed := fun target => by
    simpa only [Head.map_labels] using (graph.fullHead_lower role (heads target)).1
  refine ⟨valid, ⟨?_, ?_⟩⟩
  · intro target source belongs
    exact graph.fullHead_ready role (heads target) source belongs
  · intro target source belongs
    refine ⟨endpoint.head target, rfl, valid target, ?_⟩
    intro frontier exposed menu offered
    have bounds := graph.fullHead_lower role (heads target)
    exact (bounds.2 menu ⟨source, belongs, frontier, exposed, offered⟩).unmap_left encode

theorem projectAt_menu_candidate {endpoint : Local.Graph Role Label SortName} {start : S}
    (success : graph.projectAt role start = some endpoint) :
    endpoint.WellFormed ∧ ∃ related : endpoint.State → S → Prop,
      related endpoint.start start ∧ graph.MenuCandidate role endpoint.observe related := by
  obtain ⟨encode, root, heads⟩ := projectAt_respects_heads success
  obtain ⟨valid, candidate⟩ := menu_candidate_of_encoding heads
  refine ⟨valid, fun target source => (encode target).getLsb source = true, ?_, candidate⟩
  change (encode endpoint.start).getLsb start = true
  rw [root]
  exact mem_singleton_subset.mpr rfl

/-- A successful graph projection itself gives a menu candidate rooted at the
initial global state. Its related states are exactly the represented subsets. -/
theorem projectFull_menu_candidate {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    endpoint.WellFormed ∧ ∃ related : endpoint.State → S → Prop,
      related endpoint.start graph.start ∧ graph.MenuCandidate role endpoint.observe related :=
  projectAt_menu_candidate success

private theorem MenuCandidate.solve {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {state : State} {start : S} (root : related state start) :
    ∃ endpoint : Local.Graph Role Label SortName, graph.projectAt role start = some endpoint ∧
      ∃ encode : endpoint.State → K, graph.BoundsSubset related state (encode endpoint.start) ∧
        ∀ target, graph.fullHead role (encode target) = some ((endpoint.head target).map encode) := by
  let initial := BitVec.twoPow graph.size start.val
  have initialBound : graph.BoundsSubset related state initial := by
    refine ⟨⟨start, mem_singleton_subset.mpr rfl⟩, ?_⟩
    intro source present
    obtain rfl := mem_singleton_subset.mp present
    exact root
  have succeeds := projectAt_of_head_closed (graph := graph) (role := role) (start := start)
    (fun key => ∃ current, graph.BoundsSubset related current key) ⟨state, initialBound⟩ (by
      rintro key ⟨current, bound⟩
      obtain ⟨_, head, _, _, observed, lower⟩ := candidate.subset_head functional bound
      refine ⟨head, observed, ?_⟩
      intro alt present
      obtain ⟨next, _, _, _, related⟩ := lower.covers_alternatives alt present
      exact ⟨next.next, related⟩)
  obtain ⟨endpoint, projected⟩ := Option.isSome_iff_exists.mp succeeds
  obtain ⟨encode, rootKey, heads⟩ := projectAt_respects_heads projected
  exact ⟨endpoint, projected, encode, rootKey.symm ▸ initialBound, heads⟩

private theorem MenuCandidate.linked_head {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {endpoint : Local.Graph Role Label SortName} {encode : endpoint.State → K}
    {state : State} {target : endpoint.State}
    (represents : graph.fullHead role (encode target) = some ((endpoint.head target).map encode))
    (bound : graph.BoundsSubset related state (encode target)) :
    ∃ head, observe state head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      Head.Half (fun current target => graph.BoundsSubset related current (encode target)) head
        (endpoint.head target) := by
  obtain ⟨first, last, observesFirst, unique, observesLast, lower⟩ := candidate.subset_head functional bound
  have same := Option.some.inj (observesLast.symm.trans represents)
  subst last
  exact ⟨first, observesFirst, unique, lower.unmap_right encode⟩

private theorem MenuCandidate.below_encoded {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {endpoint : Local.Graph Role Label SortName} {encode : endpoint.State → K}
    (heads : ∀ target, graph.fullHead role (encode target) = some ((endpoint.head target).map encode))
    {state : State} {target : endpoint.State} (bound : graph.BoundsSubset related state (encode target)) :
    HalfSub observe endpoint.observe state target := by
  refine HalfSub.coinduct observe endpoint.observe
    (fun current target => graph.BoundsSubset related current (encode target)) ?_ state target bound
  intro current target bound
  obtain ⟨first, exposed, _, lower⟩ := candidate.linked_head functional (heads target) bound
  exact ⟨first, endpoint.head target, exposed, rfl, lower⟩

/-- The solver succeeds for every rooted menu candidate, and every such
candidate is a half subtype of the returned endpoint. -/
theorem projectAt_of_menu_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {state : State} {start : S} (root : related state start) :
    ∃ endpoint, graph.projectAt role start = some endpoint ∧
      HalfSub observe endpoint.observe state endpoint.start := by
  obtain ⟨endpoint, projected, encode, initial, heads⟩ := candidate.solve functional root
  exact ⟨endpoint, projected, candidate.below_encoded functional heads initial⟩

theorem projectFull_of_menu_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {state : State} (root : related state graph.start) :
    ∃ endpoint, graph.projectFull role = some endpoint ∧
      HalfSub observe endpoint.observe state endpoint.start :=
  projectAt_of_menu_candidate candidate functional root

/-- Every successor offered at the frontier of a projected control state
also has an independently computed projection. -/
theorem projectAt_frontier_child {source : S} {endpoint : Local.Graph Role Label SortName}
    {frontier : List (Head Role Label SortName S)} {head : Head Role Label SortName S}
    {alt : Alternative Label SortName S} (success : graph.projectAt role source = some endpoint)
    (exposes : graph.ExposesFrontier role source frontier) (inFrontier : head ∈ frontier)
    (offered : alt ∈ head.alternatives) :
    (graph.projectAt role alt.next).isSome := by
  obtain ⟨_, _, start, candidate⟩ := projectAt_menu_candidate success
  obtain ⟨_, _, _, menus⟩ := candidate.exposes start
  obtain ⟨_, _, _, _, linked⟩ := (menus exposes head inFrontier).covers_alternatives alt offered
  obtain ⟨child, computed, _⟩ := projectAt_of_menu_candidate candidate endpoint.observe_functional linked
  exact Option.isSome_iff_exists.mpr ⟨child, computed⟩

/-- A candidate that also reflects each contributing menu is bisimilar to
the full projection. Both directions use the same continuation relation. -/
theorem projectFull_bisimilar_of_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    (reflects : ∀ {state source head frontier}, related state source → observe state head →
      graph.ExposesFrontier role source frontier →
        ∀ menu ∈ frontier, Head.Half (fun source state => related state source) menu head)
    {state : State} (root : related state graph.start) :
    ∃ endpoint, graph.projectFull role = some endpoint ∧
      Bisimilar observe endpoint.observe state endpoint.start := by
  obtain ⟨endpoint, projected, encode, initial, heads⟩ := candidate.solve functional root
  refine ⟨endpoint, projected, fun current target => graph.BoundsSubset related current (encode target), initial, ?_⟩
  intro current target bound
  obtain ⟨head, visible, unique, lower⟩ := candidate.linked_head functional (heads target) bound
  obtain ⟨source, present⟩ := bound.1
  have relatedSource := bound.2 source present
  obtain ⟨frontier, found⟩ := Option.isSome_iff_exists.mp
    ((graph.frontiers_isSome_iff role).mpr (candidate.ready relatedSource))
  have exposes := graph.frontiers_sound role found
  cases frontier with
  | nil => exact (exposes.nonempty graph role rfl).elim
  | cons menu more =>
    have covers := (graph.fullHead_lower role (heads target)).2 menu
      ⟨source, present, _, exposes, List.mem_cons_self⟩
    have reflected := reflects relatedSource visible exposes menu List.mem_cons_self
    have reverse : Head.Half (fun _ _ => True) (endpoint.head target) head :=
      (covers.unmap_left encode).trans reflected (fun _ _ => trivial)
    exact ⟨head, _, visible, rfl, lower, lower.reverse_with reverse unique⟩

theorem projectFull_equivalent_of_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    (reflects : ∀ {state source head frontier}, related state source → observe state head →
      graph.ExposesFrontier role source frontier →
        ∀ menu ∈ frontier, Head.Half (fun source state => related state source) menu head)
    {state : State} (root : related state graph.start) :
    ∃ endpoint, graph.projectFull role = some endpoint ∧
      HalfSub observe endpoint.observe state endpoint.start ∧
      HalfSub endpoint.observe observe endpoint.start state := by
  obtain ⟨endpoint, projected, equivalent⟩ := projectFull_bisimilar_of_candidate candidate functional reflects root
  exact ⟨endpoint, projected, equivalent.half, equivalent.symm.half⟩

/-- The independent projections of a nonempty subset have the given endpoint
state as their greatest lower bound under half subtyping. -/
structure IsSubsetMeet (endpoint : Local.Graph Role Label SortName) (target : endpoint.State) (key : K)
    (components : {source : S // key.getLsb source = true} → Local.Graph Role Label SortName) : Prop where
  nonempty : ∃ source, key.getLsb source = true
  projects : ∀ source, graph.projectAt role source.val = some (components source)
  lower : ∀ source, HalfSub endpoint.observe (components source).observe target (components source).start
  greatest : ∀ {Witness : Type} {observe : Observe Role Label SortName Witness},
    observe.Functional →
    (∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup) →
    ∀ {state}, (∀ source, HalfSub observe (components source).observe state (components source).start) →
      HalfSub observe endpoint.observe state target

private def BelowCandidate (observe : O) (state : State) (source : S) : Prop :=
  ∃ (projection : Local.Graph Role Label SortName) (related : projection.State → S → Prop),
    graph.MenuCandidate role projection.observe related ∧
      ∃ target, related target source ∧ HalfSub observe projection.observe state target

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem belowCandidate_is_candidate {observe : O}
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup) :
    graph.MenuCandidate role observe (graph.BelowCandidate (role := role) observe) where
  ready := by
    rintro _ _ ⟨_, _, candidate, _, same, _⟩
    exact candidate.ready same
  exposes := by
    rintro state source ⟨projection, related, candidate, target, same, lower⟩
    obtain ⟨left, right, exposesLeft, exposesRight, below⟩ := lower.heads
    obtain ⟨other, visible, _, covers⟩ := candidate.exposes same
    obtain rfl := projection.observe_functional exposesRight visible
    refine ⟨left, exposesLeft, unique exposesLeft, ?_⟩
    intro frontier offered menu member
    exact below.trans (covers offered menu member) (fun bound relatedTarget =>
      ⟨projection, related, candidate, _, relatedTarget, bound⟩)

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem hiddenChild_ready {parent : S} {alt : Alternative Label SortName S}
    (hidden : ¬ (graph.head parent).involves role) (offered : alt ∈ (graph.head parent).alternatives)
    (ready : graph.HeadReady role parent) : graph.HeadReady role alt.next := by
  cases ready with
  | visible here => exact (hidden here).elim
  | absent absent => exact .absent (fun later => absent (.later offered later))
  | hidden _ children => exact children alt offered

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem ExposesFrontier.includes_hiddenChild {parent : S} {alt : Alternative Label SortName S}
    {outer inner : List (Head Role Label SortName S)}
    (hidden : ¬ (graph.head parent).involves role) (offered : alt ∈ (graph.head parent).alternatives)
    (parentFrontier : graph.ExposesFrontier role parent outer)
    (childFrontier : graph.ExposesFrontier role alt.next inner) : inner ⊆ outer := by
  cases parentFrontier with
  | absent absent =>
    have ended := childFrontier.unique graph role (.absent (fun later => absent (.later offered later)))
    subst inner
    exact fun _ present => present
  | sender node sends => exact (hidden (node ▸ Or.inl sends)).elim
  | receiver node receives => exact (hidden (node ▸ Or.inr receives)).elim
  | hidden _ _ resume children =>
    let child : {entry // entry ∈ (graph.head parent).alternatives} := ⟨alt, offered⟩
    have same := childFrontier.unique graph role (children child)
    intro menu present
    exact List.mem_flatMap.mpr ⟨child, List.mem_attach _ child, same ▸ present⟩

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem MenuCandidate.include_hiddenChildren {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) :
    graph.MenuCandidate role observe (fun localState source => related localState source ∨
      ∃ parent, related localState parent ∧ ¬ (graph.head parent).involves role ∧
        ∃ alt ∈ (graph.head parent).alternatives, alt.next = source) := by
  constructor
  · intro localState source linked
    rcases linked with here | ⟨parent, above, hidden, alt, offered, rfl⟩
    · exact candidate.ready here
    · exact hiddenChild_ready hidden offered (candidate.ready above)
  · intro localState source linked
    rcases linked with here | ⟨parent, above, hidden, alt, offered, rfl⟩
    · obtain ⟨head, visible, unique, all⟩ := candidate.exposes here
      exact ⟨head, visible, unique, fun exposed menu member => (all exposed menu member).mono (fun proof => .inl proof)⟩
    · obtain ⟨head, visible, unique, all⟩ := candidate.exposes above
      obtain ⟨frontier, found⟩ := Option.isSome_iff_exists.mp
        ((graph.frontiers_isSome_iff role).mpr (candidate.ready above))
      have outer := graph.frontiers_sound role found
      refine ⟨head, visible, unique, ?_⟩
      intro inner exposed menu member
      exact (all outer menu (outer.includes_hiddenChild hidden offered exposed member)).mono (fun proof => .inl proof)

/-- At an invisible branch, the computed endpoint is a common lower bound of
the independently computed endpoints of all immediate successors. -/
theorem projectAt_hidden_children {parent : S} {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectAt role parent = some endpoint)
    (hidden : ¬ (graph.head parent).involves role)
    {alt : Alternative Label SortName S} (offered : alt ∈ (graph.head parent).alternatives) :
    ∃ child, graph.projectAt role alt.next = some child ∧
      HalfSub endpoint.observe child.observe endpoint.start child.start := by
  obtain ⟨_, related, root, candidate⟩ := projectAt_menu_candidate success
  exact projectAt_of_menu_candidate candidate.include_hiddenChildren endpoint.observe_functional
    (.inr ⟨parent, root, hidden, alt, offered, rfl⟩)

/-- The projection of a hidden choice is the greatest common lower bound
of the independently projected immediate successors. -/
theorem projectAt_hidden_greatest {parent : S} {endpoint : Local.Graph Role Label SortName}
    {observe : O} {state : State}
    {components : {alt // alt ∈ (graph.head parent).alternatives} → Local.Graph Role Label SortName}
    (projected : graph.projectAt role parent = some endpoint)
    (hidden : ¬ (graph.head parent).involves role)
    (nonempty : (graph.head parent).alternatives ≠ [])
    (projects : ∀ alt, graph.projectAt role alt.val.next = some (components alt))
    (functional : observe.Functional)
    (unique : ∀ {state head}, observe state head → (head.alternatives.map Alternative.label).Nodup)
    (common : ∀ alt, HalfSub observe (components alt).observe state (components alt).start) :
    HalfSub observe endpoint.observe state endpoint.start := by
  let extended (localState : State) (source : S) :=
    graph.BelowCandidate (role := role) observe localState source ∨ (localState = state ∧ source = parent)
  have base := belowCandidate_is_candidate (graph := graph) (role := role) (observe := observe) unique
  have child (alt : {entry // entry ∈ (graph.head parent).alternatives}) :
      graph.BelowCandidate (role := role) observe state alt.val.next := by
    obtain ⟨_, related, initial, candidate⟩ := projectAt_menu_candidate (projects alt)
    exact ⟨components alt, related, candidate, _, initial, common alt⟩
  obtain ⟨_, _, initial, candidate⟩ := projectAt_menu_candidate projected
  obtain ⟨alt, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨head, visible, distinct, _⟩ := base.exposes (child ⟨alt, member⟩)
  have covers (entry : {entry // entry ∈ (graph.head parent).alternatives})
      {frontier} (exposed : graph.ExposesFrontier role entry.val.next frontier) {menu} (inFrontier : menu ∈ frontier) :
      Head.Half extended head menu := by
    obtain ⟨other, seesOther, _, all⟩ := base.exposes (child entry)
    obtain rfl := functional seesOther visible
    exact (all exposed menu inFrontier).mono (fun proof => .inl proof)
  have expanded : graph.MenuCandidate role observe extended := by
    constructor
    · rintro localState source (here | ⟨rfl, rfl⟩)
      · exact base.ready here
      · exact candidate.ready initial
    · rintro localState source (here | ⟨rfl, rfl⟩)
      · obtain ⟨hereHead, hereVisible, hereDistinct, all⟩ := base.exposes here
        exact ⟨hereHead, hereVisible, hereDistinct, fun exposed menu member =>
          (all exposed menu member).mono (fun proof => .inl proof)⟩
      · refine ⟨head, visible, distinct, ?_⟩
        intro frontier exposed menu inFrontier
        cases exposed with
        | absent absent =>
          exact covers ⟨alt, member⟩ (.absent (fun later => absent (.later member later))) inFrontier
        | sender node sends => exact (hidden (node ▸ Or.inl sends)).elim
        | receiver node receives => exact (hidden (node ▸ Or.inr receives)).elim
        | hidden _ _ resume each =>
          obtain ⟨entry, _, offered⟩ := List.mem_flatMap.mp inFrontier
          exact covers entry (each entry) offered
  obtain ⟨other, success, below⟩ := projectAt_of_menu_candidate expanded functional
    (.inr ⟨rfl, rfl⟩ : extended state parent)
  exact Option.some.inj (success.symm.trans projected) ▸ below

/-- Every state of a full projection is a nonempty meet of independently
projected singleton states. This holds at recursive continuations as well as
at the initial state. -/
theorem projectFull_subset_meets {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    ∃ encode : endpoint.State → K, encode endpoint.start = BitVec.twoPow graph.size graph.start.val ∧
      ∀ target, ∃ components, graph.IsSubsetMeet (role := role) endpoint target (encode target) components := by
  obtain ⟨encode, start, heads⟩ := projectFull_respects_heads success
  obtain ⟨_, candidate⟩ := menu_candidate_of_encoding heads
  refine ⟨encode, start, ?_⟩
  intro target
  have nonempty := graph.fullHead_nonempty_subset role (heads target)
  have each (source : {source : S // (encode target).getLsb source = true}) :
      ∃ projection : Local.Graph Role Label SortName, graph.projectAt role source.val = some projection ∧
        HalfSub endpoint.observe projection.observe target projection.start :=
    projectAt_of_menu_candidate candidate endpoint.observe_functional source.property
  let components := fun source => Classical.choose (each source)
  have projects (source) : graph.projectAt role source.val = some (components source) :=
    (Classical.choose_spec (each source)).1
  have lower (source) : HalfSub endpoint.observe (components source).observe target (components source).start :=
    (Classical.choose_spec (each source)).2
  refine ⟨components, nonempty, projects, lower, ?_⟩
  intro Witness observe functional unique state belowAll
  have witness : graph.MenuCandidate role observe (graph.BelowCandidate (role := role) observe) :=
    belowCandidate_is_candidate unique
  have initial : graph.BoundsSubset (graph.BelowCandidate (role := role) observe) state (encode target) := by
    refine ⟨nonempty, ?_⟩
    intro source present
    let member := (⟨source, present⟩ : {source : S // (encode target).getLsb source = true})
    obtain ⟨_, related, initial, candidate⟩ := projectAt_menu_candidate (projects member)
    exact ⟨components member, related, candidate, _, initial, belowAll member⟩
  exact witness.below_encoded functional heads initial

/-- Folding the singleton projections in any enumeration of the subset
gives a graph equivalent to the projected state under half subtyping. -/
theorem IsSubsetMeet.agrees_with_fold {endpoint : Local.Graph Role Label SortName} {target : endpoint.State}
    {key : K} {components : {source : S // key.getLsb source = true} → Local.Graph Role Label SortName}
    (meet : graph.IsSubsetMeet (role := role) endpoint target key components) (valid : endpoint.WellFormed)
    {first : Local.Graph Role Label SortName} {rest : List (Local.Graph Role Label SortName)}
    (members : ∀ operand, operand ∈ first :: rest ↔ ∃ source, components source = operand) :
    ∃ merged, Local.mergeFamily first rest = some merged ∧
      HalfSub endpoint.observe merged.observe target merged.start ∧
      HalfSub merged.observe endpoint.observe merged.start target := by
  have allValid : ∀ operand ∈ first :: rest, operand.WellFormed := by
    intro operand present
    obtain ⟨source, rfl⟩ := (members operand).mp present
    exact (projectAt_menu_candidate (meet.projects source)).1
  have common : ∀ operand ∈ first :: rest, HalfSub endpoint.observe operand.observe target operand.start := by
    intro operand present
    obtain ⟨source, rfl⟩ := (members operand).mp present
    exact meet.lower source
  obtain ⟨merged, built⟩ := Option.isSome_iff_exists.mp
    (Local.mergeFamily_of_common endpoint.observe_functional valid.observed_labels allValid common)
  obtain ⟨mergedValid, semantics⟩ := Local.mergeFamily_correct allValid built
  exact ⟨merged, built, semantics.greatest endpoint.observe_functional valid.observed_labels common,
    meet.greatest merged.observe_functional mergedValid.observed_labels
      (fun source => semantics.lower _ ((members _).mpr ⟨source, rfl⟩))⟩

end Solve
end Mpst.Scoped.Control.Graph
