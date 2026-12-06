import Mpst.Process.Characteristic
import Mpst.Scoped.AsyncAvoidingPruning

namespace Mpst.Process

open Scoped (Branches)
open Scoped.Local (ObservedStep)
open Scoped.Local.Async (Action Follows Path Prunes Tree)

variable {Role Label SortName : Type} {Value : SortName → Type}

local notation "P" => Proc Role Label Value 0
local notation "L" => Scoped.Local Role Label SortName 0
local notation "I" => Inputs Role Label Value 0
local notation "T" => Tree Role Label SortName
local notation "Alts" => Branches (Direction × Role) Label SortName 0

/-- Follow a pruning through the given depth, then enforce a predicate
on the program and the residual pruning. Early termination matches the
tree's end. -/
def FollowsPruningThrough (atCut : P → T → Prop) : Nat → P → T → Prop
  | budget, program, tree =>
    (Terminates program → Tree.observes tree .end) ∧
      match budget with
      | 0 => atCut program tree
      | remaining + 1 => ∀ {direction peer message after}, Step peer message direction program after →
        ∃ next, ObservedStep Tree.observes direction peer message.label message.sorts tree next ∧
          FollowsPruningThrough atCut remaining after next

/-- Follow a pruning for a bounded number of actions. -/
abbrev FollowsPruning : Nat → P → T → Prop :=
  FollowsPruningThrough (fun _ _ => True)

/-- Forget concrete values while preserving an endpoint action's payload signature. -/
def LocalAction.toAsyncAction (action : LocalAction Role Label Value) : Action Role Label SortName :=
  ⟨action.1, action.2.1, action.2.2.label, action.2.2.sorts⟩

/-- A complete process path within the bound is a maximal path of the
prescribed pruning. -/
theorem FollowsPruning.follows_of_run {program after : P} {tree : T} {budget : Nat}
    {trace : List (LocalAction Role Label Value)}
    (policy : FollowsPruning budget program tree) (run : Run LocalAction.processStep trace program after)
    (bounded : trace.length ≤ budget) (ended : Terminates after) :
    Follows Tree.observes tree (Path.prepend (trace.map LocalAction.toAsyncAction) .end) := by
  induction run generalizing tree budget with
  | empty =>
    cases budget <;> exact (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, policy.1 ended⟩)
  | cons moves _ ih =>
    cases budget with
    | zero => simp at bounded
    | succ budget =>
      obtain ⟨next, step, follows⟩ := policy.2 moves
      refine (Follows.eq_1 _ _ _).mpr (.inr ⟨_, next, rfl, step, ?_⟩)
      simpa using ih follows (Nat.le_of_succ_le_succ bounded) ended

private theorem pruned_end {program : P} {source : L} {tree : T} (typed : Typed program source)
    (pruned : Prunes .send Scoped.Local.observes source tree) (ended : Terminates program) :
    Tree.observes tree .end := by
  obtain ⟨_, observed, rule⟩ := pruned.heads
  have atEnd : Scoped.Local.observes source .end := ⟨.end, ended.exposes_end typed, rfl⟩
  rw [Scoped.Local.observes_functional observed atEnd] at rule
  change tree.head = .end
  generalize tree.head = visible at rule ⊢
  cases rule
  rfl

private theorem lift_exposed {source head : L} {program : P}
    (exposed : Scoped.Local.Exposes source head) (typed : Typed program head) :
    ∃ lifted, Typed lifted source ∧
      ∀ {direction peer message after}, Step peer message direction lifted after →
        Step peer message direction program after := by
  induction exposed with
  | «end» | branch => exact ⟨program, typed, id⟩
  | unfold _ ih =>
    obtain ⟨lifted, hasType, steps⟩ := ih typed
    exact ⟨.roll lifted, .roll hasType, fun move => by cases move with | roll moved => exact steps moved⟩

private theorem build_inputs {atCut : P → T → Prop} {tree : T} {peer : Role} {budget : Nat} (types : Alts)
    (build : ∀ alt ∈ types.alternatives, ∃ program : P, Typed program alt.next ∧
      ∃ next, ObservedStep Tree.observes .receive peer alt.label alt.sorts tree next ∧
        FollowsPruningThrough atCut budget program next) :
    ∃ inputs : I, TypedInputs inputs types ∧
      ∀ {message after}, Inputs.Selects message after inputs →
        ∃ next, ObservedStep Tree.observes .receive peer message.label message.sorts tree next ∧
          FollowsPruningThrough atCut budget after next := by
  cases types with
  | nil => exact ⟨.nil, .nil, fun move => nomatch move⟩
  | cons label sorts first rest =>
    obtain ⟨program, typed, next, step, follows⟩ := build _ List.mem_cons_self
    obtain ⟨remaining, typedRest, followsRest⟩ := build_inputs rest (fun alt member =>
      build alt (List.mem_cons_of_mem _ member))
    refine ⟨.cons label sorts (fun _ => program) remaining, .cons (fun _ => typed) typedRest, ?_⟩
    intro message after selected
    cases selected with
    | here => exact ⟨next, step, follows⟩
    | there later => exact followsRest later
termination_by sizeOf types
decreasing_by
  simp_wf
  have shape : types = Branches.cons label sorts first rest := eq_of_heq (by assumption)
  rw [shape]
  simp [Branches.cons.sizeOf_spec] <;> omega

/-- Follow a finite unfolding of an output pruning and install a typed
continuation at every reachable cut. -/
theorem exists_typed_following_pruning_through (value : ∀ sort, Value sort)
    {cutCondition : T → Prop} {atCut : P → T → Prop}
    (realizeCut : ∀ {source : L} {tree : T}, Prunes .send Scoped.Local.observes source tree →
      cutCondition tree → ∃ program, Typed program source ∧ atCut program tree)
    {source : L} {tree : T} (pruned : Prunes .send Scoped.Local.observes source tree) (budget : Nat)
    (cuts : tree.ForallAtCut cutCondition budget) :
    ∃ program : P, Typed program source ∧ FollowsPruningThrough atCut budget program tree := by
  induction budget generalizing source tree with
  | zero =>
    obtain ⟨program, typed, follows⟩ := realizeCut pruned cuts
    exact ⟨program, typed, pruned_end typed pruned, follows⟩
  | succ budget ih =>
    obtain ⟨_, ⟨head, exposed, view⟩, rule⟩ := pruned.heads
    have construct : ∃ program : P, Typed program head ∧
        ∀ {direction peer message after}, Step peer message direction program after →
          ∃ next, ObservedStep Tree.observes direction peer message.label message.sorts tree next ∧
            FollowsPruningThrough atCut budget after next := by
      cases head with
      | «end» =>
        exact ⟨.stop, .stop, fun step => nomatch step⟩
      | mu => cases view
      | var index => exact index.elim0
      | branch guard label sorts first rest =>
        obtain ⟨direction, peer⟩ := guard
        cases view
        change ∀ alt ∈ tree.head.alternatives, alt.next.ForallAtCut cutCondition budget at cuts
        generalize shape : tree.head = selected at rule cuts
        cases rule with
        | select included =>
          obtain ⟨alt, member, sameLabel, sameSorts, continues⟩ := included _ List.mem_cons_self
          obtain ⟨program, typed, follows⟩ := ih continues (cuts _ List.mem_cons_self)
          let chosen : Message Label Value := ⟨alt.label, alt.sorts, defaultPayload value alt.sorts⟩
          have selection : (Branches.cons label sorts first rest).Selects chosen.label chosen.sorts alt.next :=
            (Branches.selects_iff_mem _).mpr (by cases alt; exact member)
          refine ⟨.send peer chosen program, .send selection typed, ?_⟩
          intro _ _ _ _ step
          cases step
          refine ⟨_, ⟨_, shape, .choose ?_⟩, follows⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          cases alt
          cases sameLabel
          cases sameSorts
          rfl
        | retain different menu =>
          cases direction with
          | send => exact (different rfl).elim
          | receive =>
            obtain ⟨inputs, typed, follows⟩ := build_inputs (.cons label sorts first rest) (fun alt member => by
              obtain ⟨chosen, present, sameLabel, sameSorts, continues⟩ := menu.forward alt member
              obtain ⟨program, typed, follows⟩ := ih continues (cuts _ present)
              refine ⟨program, typed, chosen.next, ⟨_, shape, .choose ?_⟩, follows⟩
              obtain ⟨_, _, _⟩ := chosen
              cases sameLabel
              cases sameSorts
              exact present)
            exact ⟨.recv peer inputs, .recv typed, fun step => by cases step with | recv selected => exact follows selected⟩
    obtain ⟨headProgram, headTyping, follows⟩ := construct
    obtain ⟨program, typed, lift⟩ := lift_exposed exposed headTyping
    exact ⟨program, typed, pruned_end typed pruned, fun step => follows (lift step)⟩

/-- Realize a bounded unfolding of an output pruning by a well-typed
process. The selected output can vary across visits to a recursive type. -/
theorem exists_typed_following_pruning (value : ∀ sort, Value sort)
    {source : L} {tree : T} (pruned : Prunes .send Scoped.Local.observes source tree) (budget : Nat) :
    ∃ program : P, Typed program source ∧ FollowsPruning budget program tree := by
  have trivialCuts (depth : Nat) (tree : T) : tree.ForallAtCut (fun _ => True) depth := by
    induction depth generalizing tree with
    | zero => trivial
    | succ depth ih => exact fun next _ => ih next.next
  exact exists_typed_following_pruning_through value
    (fun {source _} _ _ => ⟨characteristic value source, characteristic_typed value source, trivial⟩)
    pruned budget (trivialCuts budget tree)

end Mpst.Process
