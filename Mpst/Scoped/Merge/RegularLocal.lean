import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Local

/-- A finite presentation of an equi-recursive local type. A continuation
points to a state in the same graph, so unfolding never copies binders. -/
structure Graph (Role Label SortName : Type) where
  State : Type
  states : List State
  allStates : ∀ state, state ∈ states
  stateEq : DecidableEq State
  start : State
  head : State → Head Role Label SortName State

variable {Role Label SortName : Type}

def Graph.observe (graph : Graph Role Label SortName) : Observe Role Label SortName graph.State :=
  fun state head => graph.head state = head

theorem Graph.observe_functional (graph : Graph Role Label SortName) : Observe.Functional graph.observe :=
  fun {_ _ _} first second => first.symm.trans second

theorem Graph.half_refl (graph : Graph Role Label SortName) (state : graph.State) :
    HalfSub graph.observe graph.observe state state :=
  HalfSub.refl (invariant := fun _ => True) (fun s _ => ⟨graph.head s, rfl, fun _ _ => trivial⟩) trivial

/-- Branch labels are unique regardless of their payload signatures. -/
def Graph.WellFormed (graph : Graph Role Label SortName) : Prop :=
  ∀ s, ((graph.head s).alternatives.map Alternative.label).Nodup

theorem Graph.observed_step {graph : Graph Role Label SortName} {state after : graph.State}
    {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName} :
    ObservedStep graph.observe dir peer label sorts state after ↔
      Head.Step dir peer label sorts (graph.head state) after := by
  constructor
  · rintro ⟨_, rfl, step⟩
    exact step
  · intro step
    exact ⟨_, rfl, step⟩

end Mpst.Scoped.Local
