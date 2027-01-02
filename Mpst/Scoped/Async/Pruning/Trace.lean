import Mpst.Scoped.Async.Subtyping.Decomposition
import Mpst.Scoped.Async.Execution.EndpointTrace
import Mpst.Scoped.Async.Execution.MatchedPrefix

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A : Type}

local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName

/-- Run an observed endpoint against the given action signatures. -/
def FollowTrace (observe : Observe Role Label SortName A) (trace : List Act) (before after : A) : Prop :=
  Run (fun (action : Act) => ObservedStep observe action.direction action.peer action.label action.sorts)
    trace before after

/-- Follow any legal matches until the finite tester cannot supply another
action. Each match removes one action from the tester's remaining trace. -/
theorem FollowTrace.exists_maximal_match (observe : Observe Role Label SortName A)
    (source : A) (tested : List Act) :
    ∃ (done pending : List Act) (cut : A), FollowTrace observe done source cut ∧
      Refinement.MatchesPrefix done tested pending ∧
      ¬ ∃ (action : Act) (next : A) (skipped later : List Act),
        ObservedStep observe action.direction action.peer action.label action.sorts cut next ∧
        pending = skipped ++ action :: later ∧ ∀ prior ∈ skipped, action.CanOvertake prior := by
  classical
  by_cases advances : ∃ (action : Act) (next : A) (skipped later : List Act),
      ObservedStep observe action.direction action.peer action.label action.sorts source next ∧
      tested = skipped ++ action :: later ∧ ∀ prior ∈ skipped, action.CanOvertake prior
  · obtain ⟨action, next, skipped, later, step, rfl, canCross⟩ := advances
    obtain ⟨done, pending, cut, walk, matched, blocked⟩ := FollowTrace.exists_maximal_match observe next (skipped ++ later)
    exact ⟨action :: done, pending, cut, .cons step walk, .advance action skipped later canCross matched, blocked⟩
  · exact ⟨[], tested, source, .empty, .empty _, advances⟩
termination_by tested.length
decreasing_by simp_wf; simp_all [List.length_append]

namespace Pruning.Menu

theorem map_children {B : Type} {related : A → B → Prop}
    (child : Alternative Label SortName A → B) (alternatives : List (Alternative Label SortName A))
    (valid : ∀ alt ∈ alternatives, related alt.next (child alt)) :
    Pruning.Menu related alternatives (alternatives.map fun alt => alt.map (fun _ => child alt)) := by
  induction alternatives with
  | nil => exact .nil
  | cons first rest ih =>
    obtain ⟨label, sorts, next⟩ := first
    exact .cons rfl rfl (valid _ List.mem_cons_self)
      (ih (fun alt present => valid alt (List.mem_cons_of_mem _ present)))

end Pruning.Menu

/-- A selected action in the resolved direction is a singleton head,
with the supplied pruning as its continuation. -/
theorem Prunes.select_head {observe : Observe Role Label SortName A} {direction : Direction}
    {state next : A} {peer : Role} {label : Label} {sorts : List SortName} {residual : BranchTree}
    (moved : ObservedStep observe direction peer label sorts state next)
    (continues : Prunes direction observe next residual) :
    Prunes direction observe state (Tree.graft (.choice direction peer ⟨label, sorts, residual⟩ [])) := by
  obtain ⟨_, observed, step⟩ := moved
  cases step with
  | choose present =>
    refine (Prunes.eq_1 _ _ _ _).mpr ⟨_, observed, ?_⟩
    rw [Tree.head_graft]
    apply Pruning.Rule.select
    intro alternative member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, present, rfl, rfl, continues⟩

private theorem Prunes.prepend_choice {observe : Observe Role Label SortName A} {resolve direction : Direction}
    {state : A} {peer : Role} {selected : Alternative Label SortName A}
    {first : Alternative Label SortName A} {rest : List (Alternative Label SortName A)} {residual : BranchTree}
    (observed : observe state (.choice direction peer first rest)) (present : selected ∈ first :: rest)
    (continues : Prunes resolve observe selected.next residual)
    (pruneOther : ∀ alt ∈ first :: rest, ∃ tree, Prunes resolve observe alt.next tree) :
    ∃ tree, Prunes resolve observe state tree ∧
      ObservedStep Tree.observes direction peer selected.label selected.sorts tree residual := by
  classical
  by_cases picks : direction = resolve
  · subst direction
    let only := selected.map (fun _ => residual)
    let tree := Tree.graft (.choice resolve peer only [])
    refine ⟨tree, ?_, ⟨.choice resolve peer only [], Tree.head_graft _, ?_⟩⟩
    · exact Prunes.select_head ⟨_, observed, .choose (by cases selected; exact present)⟩ continues
    · cases selected
      exact .choose List.mem_cons_self
  · let child (alt : Alternative Label SortName A) : BranchTree :=
      if alt = selected then residual
      else if proof : alt ∈ first :: rest then (pruneOther alt proof).choose else fun _ => .end
    let useChild (alt : Alternative Label SortName A) := alt.map (fun _ => child alt)
    let tree := Tree.graft (.choice direction peer (useChild first) (rest.map useChild))
    have validatedChild : ∀ alt ∈ first :: rest, Prunes resolve observe alt.next (child alt) := by
      intro alt member
      by_cases same : alt = selected
      · subst alt
        simpa [child] using continues
      · simpa only [child, same, ite_false, dite_eq_left member] using (pruneOther alt member).choose_spec
    refine ⟨tree, (Prunes.eq_1 _ _ _ _).mpr ⟨_, observed, ?_⟩,
      ⟨.choice direction peer (useChild first) (rest.map useChild), Tree.head_graft _, ?_⟩⟩
    · change Pruning.Rule _ _ _ tree.head
      rw [Tree.head_graft]
      exact .retain picks (Pruning.Menu.map_children child (first :: rest) validatedChild)
    · have retained : useChild selected ∈ useChild first :: rest.map useChild := List.mem_map_of_mem present
      apply Head.Step.choose
      change ⟨selected.label, selected.sorts, residual⟩ ∈ useChild first :: rest.map useChild
      have exactChild : useChild selected = ⟨selected.label, selected.sorts, residual⟩ := by
        simp [useChild, Alternative.map, child]
      exact exactChild ▸ retained

/-- Extending a pruned tree backwards can prescribe a finite local run.
A repeated local state can make different selections at its different visits. -/
theorem Prunes.prepend_trace {observe : Observe Role Label SortName A} {resolve : Direction}
    {invariant : A → Prop} (functional : observe.Functional)
    (progress : ∀ state, invariant state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    {before after : A} {trace : List Act} {residual : BranchTree}
    (valid : invariant before) (steps : FollowTrace observe trace before after)
    (last : Prunes resolve observe after residual) :
    ∃ tree, Prunes resolve observe before tree ∧ FollowTrace Tree.observes trace tree residual := by
  induction steps with
  | empty => exact ⟨residual, last, .empty⟩
  | @cons event start middle finish more step _ ih =>
    obtain ⟨_, observed, moved⟩ := step
    obtain ⟨_, observed', children⟩ := progress start valid
    obtain rfl := functional observed' observed
    cases moved with
    | choose present =>
      have nextValid := children _ present
      obtain ⟨tree, treePrunes, residualRun⟩ := ih nextValid last
      have otherPrunes := fun alt member =>
        Prunes.exists_of_progress progress resolve (children alt member)
      obtain ⟨root, rootPrunes, firstMove⟩ :=
        Prunes.prepend_choice observed present treePrunes otherPrunes
      exact ⟨root, rootPrunes, .cons firstMove residualRun⟩

/-- The finite local behaviour of a validated endpoint can be included in
a single-input or single-output decomposition. -/
theorem exists_pruning_of_local_run [DecidableEq Label] {resolve : Direction}
    {before after : Local Role Label SortName 0} {trace : List Act}
    (guarded : before.guarded) (unique : before.distinctLabels)
    (steps : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
      trace before after) :
    ∃ tree residual, Prunes resolve observes before tree ∧ FollowTrace Tree.observes trace tree residual := by
  obtain ⟨inv, valid, headProgress⟩ := validated_observations guarded unique
  have progress : ∀ state, inv state →
      ∃ head, observes state head ∧ ∀ alt ∈ head.alternatives, inv alt.next := by
    intro state active
    obtain ⟨head, headView, _, children⟩ := headProgress state active
    exact ⟨head, headView, children⟩
  have walk : FollowTrace observes trace before after ∧ inv after := by
    clear guarded unique headProgress
    induction steps with
    | empty => exact ⟨.empty, valid⟩
    | @cons event start middle finish rest move _ ih =>
      have observed := observes_step_iff.mpr move
      have ⟨_, headView, step⟩ := observed
      obtain ⟨_, headView', children⟩ := progress start valid
      obtain rfl := observes_functional headView' headView
      cases step with
      | choose present =>
        obtain ⟨walk, valid⟩ := ih (children _ present)
        exact ⟨.cons observed walk, valid⟩
  obtain ⟨residual, pruned⟩ := Prunes.exists_of_progress progress resolve walk.2
  obtain ⟨tree, prunes, lifted⟩ := Prunes.prepend_trace observes_functional progress valid walk.1 pruned
  exact ⟨tree, residual, prunes, lifted⟩

/-- A finite observed run can be prefixed to any maximal path from its
residual state. -/
theorem FollowTrace.prepend_path {observe : Observe Role Label SortName A}
    {trace : List Act} {before after : A} {path : Path Act}
    (steps : FollowTrace observe trace before after) (follows : Follows observe after path) :
    Follows observe before (Path.prepend trace path) := by
  induction steps with
  | empty => exact follows
  | @cons action start middle finish rest move _ ih =>
    apply (Follows.eq_1 _ _ _).mpr
    refine .inr ⟨action, middle, rfl, move, ?_⟩
    simpa only [Path.prepend_cons, Path.cons_tail] using ih follows

/-- Split a maximal path at a finite prefix, keeping both the observed
steps and the remaining maximal path. -/
theorem Follows.split_prefix {observe : Observe Role Label SortName A}
    {trace : List Act} {before : A} {path : Path Act}
    (follows : Follows observe before (Path.prepend trace path)) :
    ∃ after, FollowTrace observe trace before after ∧ Follows observe after path := by
  induction trace generalizing before with
  | nil => exact ⟨before, .empty, follows⟩
  | cons action rest ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨done, _⟩ | ⟨first, next, visible, moved, suffix⟩
    · cases done
    · have same : first = action := Option.some.inj visible.symm
      subst first
      have remaining : Follows observe next (Path.prepend rest path) := by
        simpa only [Path.prepend_cons, Path.cons_tail] using suffix
      obtain ⟨after, steps, ends⟩ := ih remaining
      exact ⟨after, .cons moved steps, ends⟩

end Mpst.Scoped.Local.Async

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

/-- The local trace of a finite FIFO run extends to a maximal path through
a pruning of the initial endpoint, for either choice of pruned direction. -/
theorem Configuration.pruned_endpoint_path [DecidableEq Label]
    {before after : Configuration n Label SortName} {trace : List (FifoEvent n Label SortName)}
    (run : Run Configuration.step trace before after) (role : Fin n) (resolve : Direction)
    (guarded : (before.endpoints role).guarded) (unique : (before.endpoints role).distinctLabels) :
    ∃ tree tail, Local.Async.Prunes resolve Local.observes (before.endpoints role) tree ∧
      Local.Async.Follows Local.Async.Tree.observes tree
        (Local.Async.Path.prepend (endpointTrace role trace) tail) := by
  obtain ⟨tree, residual, prunes, steps⟩ :=
    Local.Async.exists_pruning_of_local_run guarded unique (resolve := resolve) (Configuration.endpoint_run run role)
  obtain ⟨tail, follows⟩ := Local.Async.Tree.exists_path residual
  exact ⟨tree, tail, prunes, steps.prepend_path follows⟩

end Mpst.Scoped.Async
