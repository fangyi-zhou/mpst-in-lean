import Mpst.Process.Async.Pruning.AvoidingOutputPolicy
import Mpst.Process.Async.Pruning.BoundedOutputPruning
import Mpst.Scoped.Async.Subtyping.RegularRefutation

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

/-- An executed path of the constructed program preserves the selected
prefix and uses only action keys of a matching witness suffix. -/
theorem FollowsPruningThrough.restricts_of_executes {program : P} {tree : T} {budget : Nat}
    {actual : Path (Action Role Label SortName)}
    (follows : FollowsPruningThrough HasCoveringContinuation budget program tree)
    (executed : ExecutesPath program actual) :
    ∃ witness, Follows Tree.observes tree witness ∧ Path.Restricts budget witness actual := by
  classical
  induction budget generalizing program tree actual with
  | zero =>
    obtain ⟨witness, chosen, type, typed, keeps⟩ := follows.2
    refine ⟨witness, chosen, ?_⟩
    rintro direction peer ⟨index, action, present, sameDirection, samePeer⟩
    have allowed := executed.allGuards typed keeps present
    exact Classical.byContradiction (by simpa only [sameDirection, samePeer] using allowed)
  | succ budget ih =>
    rcases (ExecutesPath.eq_1 _ _).mp executed with ⟨ended, stops⟩ | ⟨concrete, after, head, moves, continues⟩
    · have sameEnd : ∀ n : Nat, Path.Restricts n (.end : Path (Action Role Label SortName)) .end := by
        intro n
        induction n with
        | zero => exact fun _ _ present => present
        | succ n ih => exact ⟨rfl, ih⟩
      exact ⟨.end, (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, follows.1 stops⟩), (Path.eq_end ended).symm ▸ sameEnd _⟩
    · obtain ⟨next, step, still⟩ := follows.2 moves
      obtain ⟨witness, walked, restricted⟩ := ih still continues
      refine ⟨.cons concrete.toAsyncAction witness, ?_, head, ?_⟩
      · exact (Follows.eq_1 _ _ _).mpr (.inr ⟨_, next, rfl, step, by simpa using walked⟩)
      · simpa only [Path.cons_tail] using restricted

end Mpst.Process
