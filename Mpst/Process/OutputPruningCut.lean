import Mpst.Process.AvoidingOutputPolicy
import Mpst.Process.BoundedOutputPruning
import Mpst.Scoped.AsyncRegularRefutation

namespace Mpst.Process

open Scoped.Local.Async (Action Follows Path Prunes Tree)

variable {Role Label SortName : Type} {Value : SortName → Type}

local notation "P" => Proc Role Label Value 0
local notation "L" => Scoped.Local Role Label SortName 0
local notation "T" => Tree Role Label SortName

/-- Install a typed continuation that avoids the required peer and
direction pairs at each reachable cut of an unfolded output pruning. -/
theorem exists_typed_following_pruning_avoiding_at_cut (value : ∀ sort, Value sort)
    {source : L} {tree : T} (pruned : Prunes .send Scoped.Local.observes source tree)
    (budget : Nat) (forbidden : T → Direction → Role → Prop)
    (cuts : tree.ForallAtCut (fun residual => residual.Avoids (forbidden residual)) budget) :
    ∃ program : P, Typed program source ∧ FollowsPruningThrough
      (fun program residual => ∃ policy : L, Typed program policy ∧
        policy.AllGuards (fun guard => ¬ forbidden residual guard.1 guard.2)) budget program tree := by
  apply exists_typed_following_pruning_through value _ pruned budget cuts
  intro current residual selected avoids
  obtain ⟨policy, pruning, allowed⟩ := OutputPruning.exists_avoiding selected avoids
  exact ⟨characteristic value policy, pruning.characteristic_typed value, policy,
    characteristic_typed value policy, allowed⟩

/-- The continuation at the cut has a typing that uses only action keys
occurring in one maximal path of the original residual tree. -/
def HasCoveringContinuation (program : P) (tree : T) : Prop :=
  ∃ witness : Path (Action Role Label SortName), Follows Tree.observes tree witness ∧
    ∃ policy : L, Typed program policy ∧
      policy.AllGuards (fun guard => ¬ ¬ witness.Occurs (fun action => action.direction = guard.1 ∧ action.peer = guard.2))

/-- When each cut has a covering suffix, a typed program follows the
chosen unfolded prefix and thereafter introduces no absent action keys. -/
theorem exists_typed_following_pruning_with_covering_cuts (value : ∀ sort, Value sort)
    {source : L} {tree : T} (pruned : Prunes .send Scoped.Local.observes source tree)
    (budget : Nat) (cuts : tree.ForallAtCut Tree.HasCoveringPath budget) :
    ∃ program : P, Typed program source ∧ FollowsPruningThrough HasCoveringContinuation budget program tree := by
  apply exists_typed_following_pruning_through value _ pruned budget cuts
  rintro current residual selected ⟨witness, follows, covers⟩
  let forbidden direction peer := ¬ witness.Occurs (fun action => action.direction = direction ∧ action.peer = peer)
  have avoids : residual.Avoids forbidden := by
    apply Tree.avoids_of_paths
    rintro other walked ⟨index, action, present, excluded⟩
    exact excluded (covers other walked action.direction action.peer ⟨index, action, present, rfl, rfl⟩)
  obtain ⟨policy, pruning, allowed⟩ := OutputPruning.exists_avoiding selected avoids
  exact ⟨characteristic value policy, pruning.characteristic_typed value, witness, follows,
    policy, characteristic_typed value policy, allowed⟩

end Mpst.Process
