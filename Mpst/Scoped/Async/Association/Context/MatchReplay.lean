import Mpst.Scoped.Async.Association.Send.Context
import Mpst.Scoped.Async.Pruning.Replay

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

local notation "T" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act

variable {subsort : SortName → SortName → Prop}
variable {peer : Role} {label : Label} {sorts : List SortName}

local notation "Wanted" => (Action.mk Direction.send peer label sorts : Act)

private def prependSend (peer : Role) (label : Label) (sorts : List SortName) (tree : T) : T :=
  Tree.graft (.choice .send peer ⟨label, sorts, tree⟩ [])

private theorem prependSend_distinct {tree : T} (distinct : tree.DistinctLabels) :
    (prependSend peer label sorts tree).DistinctLabels := by
  apply Tree.DistinctLabels.of_head (Tree.head_graft _)
  · simp [Head.alternatives]
  · intro alt member
    change alt ∈ [⟨label, sorts, tree⟩] at member
    obtain rfl := List.mem_singleton.mp member
    exact distinct

private theorem prependSend_agrees {first second : T} {depth : Nat}
    (agrees : first.AgreesThrough (depth - 1) second) :
    (prependSend peer label sorts first).AgreesThrough depth (prependSend peer label sorts second) := by
  cases depth with
  | zero => trivial
  | succ depth =>
    simp only [Tree.AgreesThrough, Tree.MatchesThrough, prependSend, Tree.head_graft]
    exact ⟨trivial, trivial, .cons rfl rfl agrees .nil⟩

private theorem erased_overtaking {skipped : List Act}
    (legal : ∀ prior ∈ skipped, (Wanted).CanOvertake prior) :
    ∀ prior ∈ skipped.map Action.erasePayloads, (Wanted).erasePayloads.CanOvertake prior := by
  intro prior present
  obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
  exact legal original member

private theorem erased_stop {matched : Act} (compared : (Wanted).Subsort subsort matched)
    (tail : Path (Action Role Label Unit)) : (Wanted).erasePayloads.StopsAt (.cons matched.erasePayloads tail) := by
  apply Action.stops_at_cons
  simp [Action.CanOvertake, Action.erasePayloads, ← compared.1, ← compared.2.1]

/-- Around a fixed pruning pair, finite agreement of its SO and SI choices
suffices to keep the selected output at the same position in a matching
path. The supplied subtyping gives the new continuation witness, including
the original payload comparisons. -/
theorem AsyncSubSubsort.selected_output_match_near [DecidableEq Role]
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {source next : A} {reference : B} {leftTree rightTree : T}
    (typed : AsyncSubSubsort subsort left right source reference)
    (send : ObservedStep left .send peer label sorts source next)
    (leftPrunes : Prunes .send left next leftTree) (rightPrunes : Prunes .receive right reference rightTree)
    (leftDistinct : leftTree.DistinctLabels) (rightDistinct : rightTree.DistinctLabels) :
    ∃ leftDepth position, ∀ {otherLeft otherRight},
      Prunes .send left next otherLeft → Prunes .receive right reference otherRight →
      leftTree.AgreesThrough leftDepth otherLeft → rightTree.AgreesThrough (position + 1) otherRight →
      SelectedOutputMatch subsort peer label sorts (· = position) otherLeft otherRight := by
  obtain ⟨p, q, followsLeft, followsRight, first⟩ := typed _ (Prunes.select_head send leftPrunes) _ rightPrunes
  obtain ⟨leftTail, rfl, _⟩ := followsLeft.singleton_head Tree.observes_functional (Tree.head_graft _)
  obtain ⟨matched, skipped, rightTail, rfl, compared, legal, _⟩ := first.invert_head subsort
  have replayable : Refines ((Path.cons Wanted leftTail).map Action.erasePayloads)
      (Path.prepend ((skipped ++ [matched]).map Action.erasePayloads) (rightTail.map Action.erasePayloads)) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, Path.prepend_append,
      Path.prepend_cons, Path.prepend_nil, Path.map_prepend, Path.map_cons] using first.erasePayloads subsort
  obtain ⟨capacity, _, _, replay⟩ := replayable.finite_right_prefix_forcing
  refine ⟨capacity.length - 1, skipped.length, ?_⟩
  intro otherLeft otherRight prunedLeft prunedRight leftAgreement rightAgreement
  have selectedPrunes := Prunes.select_head send prunedLeft
  obtain ⟨p, q, otherFollowsLeft, otherFollowsRight, second⟩ := typed _ selectedPrunes _ prunedRight
  have leftControlled := selectedPrunes.controlled_of_agreesThrough
    (by decide : Direction.receive ≠ .send) (prependSend_distinct leftDistinct)
    (prependSend_agrees leftAgreement) followsLeft otherFollowsLeft
  have rightControlled := prunedRight.controlled_of_agreesThrough
    (by decide : Direction.send ≠ .receive) rightDistinct rightAgreement followsRight otherFollowsRight
  have rightControlled' :
      (Path.prepend ((skipped ++ [matched]).map Action.erasePayloads) (rightTail.map Action.erasePayloads)).ControlledPrefix
        (q.map Action.erasePayloads) ((skipped ++ [matched]).map Action.erasePayloads).length .send := by
    simpa only [Path.map_prepend, Path.map_cons, List.map_append, List.map_cons, List.map_nil,
      Path.prepend_append, Path.prepend_cons, Path.prepend_nil, List.length_map, List.length_append, List.length_singleton]
      using rightControlled
  obtain ⟨suffix, same⟩ := replay (second.erasePayloads subsort) leftControlled rightControlled'
  obtain ⟨otherTail, rfl, leftWalk⟩ := otherFollowsLeft.singleton_head Tree.observes_functional (Tree.head_graft _)
  obtain ⟨otherMatch, otherSkipped, otherRightTail, rfl, otherCompared, otherLegal, follows⟩ := second.invert_head subsort
  have stopped : Path.prepend (otherSkipped.map Action.erasePayloads)
      (.cons otherMatch.erasePayloads (otherRightTail.map Action.erasePayloads)) =
      Path.prepend (skipped.map Action.erasePayloads) (.cons matched.erasePayloads suffix) := by
    simpa only [Path.map_prepend, Path.map_cons, List.map_append, List.map_cons, List.map_nil,
      Path.prepend_append, Path.prepend_cons, Path.prepend_nil] using same
  obtain ⟨positions, _⟩ := Path.stopped_prefix_unique ((Wanted).erasePayloads)
    (erased_overtaking otherLegal) (erased_overtaking legal)
    (erased_stop otherCompared (otherRightTail.map Action.erasePayloads)) (erased_stop compared suffix) stopped
  have sameLength : otherSkipped.length = skipped.length := by simpa using congrArg List.length positions
  exact ⟨otherMatch, otherSkipped, otherTail, otherRightTail, sameLength, otherCompared,
    otherLegal, otherFollowsRight, leftWalk, follows⟩

end Mpst.Scoped.Local.Async
