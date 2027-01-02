import Mpst.Scoped.Async.Association.Context.MatchReplay
import Mpst.Scoped.Async.Pruning.Compact

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type} [DecidableEq Role]

local notation "T" => Tree Role Label SortName

/-- A selected send in an asynchronous subtype has a uniform matching
bound across all SO prunings of its continuation and all SI prunings of
the reference. The pruning witnesses can be infinite. -/
theorem AsyncSubSubsort.bounded_selected_outputs
    {subsort : SortName → SortName → Prop}
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    {source next : A} {reference : B} {peer : Role} {label : Label} {sorts : List SortName}
    (typed : AsyncSubSubsort subsort left right source reference)
    (send : ObservedStep left .send peer label sorts source next)
    (leftDistinct : ∀ {tree}, Prunes .send left next tree → tree.DistinctLabels)
    (rightDistinct : ∀ {tree}, Prunes .receive right reference tree → tree.DistinctLabels) :
    ∃ height, ∀ leftTree, Prunes .send left next leftTree → ∀ rightTree, Prunes .receive right reference rightTree →
      SelectedOutputMatch subsort peer label sorts (· < height) leftTree rightTree := by
  classical
  apply Classical.byContradiction
  intro absent
  have counterexamples (bound : Nat) : ∃ pair : T × T,
      Prunes .send left next pair.1 ∧ Prunes .receive right reference pair.2 ∧
        ¬ SelectedOutputMatch subsort peer label sorts (· < bound) pair.1 pair.2 := by
    apply Classical.byContradiction
    intro noCounterexample
    apply absent
    refine ⟨bound, fun first validFirst last validLast => ?_⟩
    exact Classical.byContradiction (fun fails => noCounterexample ⟨(first, last), validFirst, validLast, fails⟩)
  let pairs (i : Nat) := (counterexamples i).choose
  have bad (i : Nat) := (counterexamples i).choose_spec
  obtain ⟨first, last, firstPrunes, lastPrunes, agrees⟩ := Prunes.exists_pair_cluster leftFunctional rightFunctional
    (fun i => (pairs i).1) (fun i => (pairs i).2) (fun i => (bad i).1) (fun i => (bad i).2.1)
  obtain ⟨leftDepth, position, replay⟩ := typed.selected_output_match_near send firstPrunes lastPrunes
    (leftDistinct firstPrunes) (rightDistinct lastPrunes)
  obtain ⟨i, later, leftAgreement, rightAgreement⟩ := agrees leftDepth (position + 1) (position + 1)
  obtain ⟨matched, skipped, leftPath, rightTail, atPosition, compared, legal, followsRight, followsLeft, refined⟩ :=
    replay (bad i).1 (bad i).2.1 leftAgreement rightAgreement
  exact (bad i).2.2
    ⟨matched, skipped, leftPath, rightTail, atPosition.symm ▸ later, compared, legal, followsRight, followsLeft, refined⟩

end Mpst.Scoped.Local.Async
