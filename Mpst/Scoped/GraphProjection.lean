import Mpst.Scoped.FullProjection

namespace Mpst.Scoped.Control.Graph

open Mpst.Scoped.Local (Alternative HalfSub Head Observe)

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
    ∃ first last, observe state first ∧ graph.fullHead role key = some last ∧
      Head.Half (graph.BoundsSubset related) first last := by
  obtain ⟨source, belongs⟩ := bound.1
  obtain ⟨head, visible, unique, _⟩ := candidate.exposes (bound.2 source belongs)
  have covers : ∀ menu, graph.FrontierMenu role key menu → Head.Half related head menu := by
    rintro menu ⟨other, present, frontier, exposes, offered⟩
    obtain ⟨_, otherHead, _, all⟩ := candidate.exposes (bound.2 other present)
    obtain rfl := functional visible otherHead
    exact all exposes menu offered
  obtain ⟨result, found, covers⟩ := graph.fullHead_of_common role bound.1
    (fun source present => candidate.ready (bound.2 source present)) unique covers
  exact ⟨head, result, visible, found,
    covers.with_target_invariant (graph.fullHead_successors_nonempty role found)⟩

/-- A successful graph projection itself gives a menu candidate rooted at the
initial global state. Its related states are exactly the represented subsets. -/
theorem projectFull_menu_candidate {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    endpoint.WellFormed ∧ ∃ related : endpoint.State → S → Prop,
      related endpoint.start graph.start ∧ graph.MenuCandidate role endpoint.observe related := by
  obtain ⟨valid, encode, root, heads⟩ := projectFull_frontier_bounds success
  let related := fun state source => (encode state).getLsb source = true
  refine ⟨valid, related, ?_, ⟨?_, ?_⟩⟩
  · change (encode endpoint.start).getLsb graph.start = true
    rw [root]
    exact mem_singleton_subset.mpr rfl
  · intro state source belongs
    exact (heads state).1 source belongs
  · intro state source belongs
    refine ⟨endpoint.head state, rfl, valid state, ?_⟩
    intro frontier sourceExposes menu offered
    exact (heads state).2 menu ⟨source, belongs, frontier, sourceExposes, offered⟩

/-- The solver succeeds for every rooted menu candidate, and every such
candidate is a half subtype of the returned endpoint. -/
theorem projectFull_of_menu_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    {state : State} (root : related state graph.start) :
    ∃ endpoint, graph.projectFull role = some endpoint ∧
      HalfSub observe endpoint.observe state endpoint.start := by
  let initial := BitVec.twoPow graph.size graph.start.val
  have initialBound : graph.BoundsSubset related state initial := by
    refine ⟨⟨graph.start, mem_singleton_subset.mpr rfl⟩, ?_⟩
    intro source present
    obtain rfl := mem_singleton_subset.mp present
    exact root
  have succeeds := projectFull_of_head_closed (graph := graph) (role := role)
    (fun key => ∃ current, graph.BoundsSubset related current key) ⟨state, initialBound⟩ (by
      rintro key ⟨current, bound⟩
      obtain ⟨_, head, _, observed, lower⟩ := candidate.subset_head functional bound
      refine ⟨head, observed, ?_⟩
      intro alt present
      obtain ⟨next, _, _, _, related⟩ := lower.covers_alternatives alt present
      exact ⟨next.next, related⟩)
  obtain ⟨endpoint, projected⟩ := Option.isSome_iff_exists.mp succeeds
  obtain ⟨encode, start, heads⟩ := projectFull_respects_heads projected
  refine ⟨endpoint, projected, ?_⟩
  apply HalfSub.coinduct observe endpoint.observe
    (fun current target => graph.BoundsSubset related current (encode target)) ?_ state endpoint.start
  · rw [start]
    exact initialBound
  · intro current target bound
    obtain ⟨first, last, observesFirst, observesLast, lower⟩ := candidate.subset_head functional bound
    have same := Option.some.inj (observesLast.symm.trans (heads target))
    subst last
    exact ⟨first, endpoint.head target, observesFirst, rfl, lower.unmap_right encode⟩

/-- When a candidate also reflects each contributing menu, it gives the
same behavior as full projection in both half-subtype directions. -/
theorem projectFull_equivalent_of_candidate {observe : O} {related : State → S → Prop}
    (candidate : graph.MenuCandidate role observe related) (functional : observe.Functional)
    (reflects : ∀ {state source head frontier}, related state source → observe state head →
      graph.ExposesFrontier role source frontier →
        ∀ menu ∈ frontier, Head.Half (fun source state => related state source) menu head)
    {state : State} (root : related state graph.start) :
    ∃ endpoint, graph.projectFull role = some endpoint ∧
      HalfSub observe endpoint.observe state endpoint.start ∧
      HalfSub endpoint.observe observe endpoint.start state := by
  obtain ⟨endpoint, projected, lower⟩ := projectFull_of_menu_candidate candidate functional root
  obtain ⟨_, encode, start, covers⟩ := projectFull_frontier_bounds projected
  refine ⟨endpoint, projected, lower, ?_⟩
  let relation (target : endpoint.State) (current : State) : Prop :=
    ∃ source, (encode target).getLsb source = true ∧ related current source
  apply HalfSub.coinduct endpoint.observe observe relation ?_ endpoint.start state
  · refine ⟨graph.start, ?_, root⟩
    rw [start]
    exact mem_singleton_subset.mpr rfl
  · rintro target current ⟨source, present, relatedSource⟩
    obtain ⟨head, visible, _, _⟩ := candidate.exposes relatedSource
    have ready := candidate.ready relatedSource
    obtain ⟨frontier, found⟩ := Option.isSome_iff_exists.mp ((graph.frontiers_isSome_iff role).mpr ready)
    have exposes := graph.frontiers_sound role found
    cases frontier with
    | nil => exact (exposes.nonempty graph role rfl).elim
    | cons menu more =>
      have covered := (covers target).2 menu ⟨source, present, _, exposes, List.mem_cons_self⟩
      have reflected := reflects relatedSource visible exposes menu List.mem_cons_self
      exact ⟨_, head, rfl, visible, covered.trans reflected (fun first second => ⟨_, first, second⟩)⟩

end Solve
end Mpst.Scoped.Control.Graph
