import Mpst.Scoped.AsyncAssociationLocalSubtyping
import Mpst.Scoped.AsyncPruningProperties

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)
local notation "BranchTree" => Tree Role Label SortName

variable (subsort : SortName → SortName → Prop)

theorem RefinesSubsort.invert_head {action : Act} {left right : Linear}
    (related : RefinesSubsort subsort (.cons action left) right) :
    ∃ (reference : Act) (skipped : List Act) (tail : Linear),
      right = .prepend skipped (.cons reference tail) ∧
      action.Subsort subsort reference ∧ (∀ prior ∈ skipped, action.CanOvertake prior) ∧
      RefinesSubsort subsort left (.prepend skipped tail) := by
  generalize same : Path.cons action left = source at related
  cases related.step subsort with
  | «end» => cases congrArg (fun path => Path.atIndex path 0) same
  | matchAction first reference skipped rest tail comparison legal _ continues =>
    have sameAction : action = first := Option.some.inj (congrArg (fun path => Path.atIndex path 0) same)
    have sameTail : left = rest := by simpa only [Path.cons_tail] using congrArg Path.tail same
    subst first
    subst rest
    exact ⟨reference, skipped, tail, rfl, comparison, legal, continues⟩

/-- A path through a singleton observation begins with its only action. -/
theorem Follows.singleton_head {observe : Observe Role Label SortName A} (functional : observe.Functional)
    {state child : A} {direction : Direction} {peer : Role} {label : Label}
    {sorts : List SortName} {path : Linear}
    (head : observe state (.choice direction peer ⟨label, sorts, child⟩ []))
    (walk : Follows observe state path) :
    ∃ tail, path = .cons ⟨direction, peer, label, sorts⟩ tail ∧ Follows observe child tail := by
  rcases (Follows.eq_1 _ _ _).mp walk with ⟨_, ended⟩ | ⟨action, after, first, moved, suffix⟩
  · cases functional head ended
  · obtain ⟨_, observed, moved⟩ := moved
    obtain rfl := functional observed head
    cases moved with
    | choose present =>
      have same := List.mem_singleton.mp present
      cases same
      exact ⟨path.tail, Path.eq_cons first, suffix⟩

theorem Follows.end_head {observe : Observe Role Label SortName A} (functional : observe.Functional)
    {state : A} {path : Linear} (ended : observe state .end) :
    Follows observe state path ↔ path = .end := by
  constructor
  · intro follows
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨empty, _⟩ | ⟨_, _, _, ⟨_, observed, moved⟩, _⟩
    · exact Path.eq_end empty
    · obtain rfl := functional observed ended
      cases moved
  · rintro rfl
    exact (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, ended⟩)

/-- The reference prefix in a refinement is an actual finite endpoint run.
The remaining maximal path is still in the same SI pruning. -/
theorem RefinesSubsort.reference_steps {observe : Observe Role Label SortName B}
    {source : B} {tree : BranchTree} {action : Act} {leftTail last : Linear}
    (related : RefinesSubsort subsort (.cons action leftTail) last)
    (pruned : Prunes .receive observe source tree) (follows : Follows Tree.observes tree last) :
    ∃ (matched : Act) (skipped : List Act) (rightTail : Linear) (residual : B) (rightResidual : BranchTree),
      action.Subsort subsort matched ∧ (∀ prior ∈ skipped, action.CanOvertake prior) ∧
      FollowTrace observe (skipped ++ [matched]) source residual ∧
      Prunes .receive observe residual rightResidual ∧ Follows Tree.observes rightResidual rightTail ∧
      RefinesSubsort subsort leftTail (.prepend skipped rightTail) := by
  obtain ⟨matched, skipped, rightTail, rfl, compared, legal, continues⟩ := related.invert_head subsort
  have split := Path.prepend_append skipped [matched] rightTail
  have followsPrefix : Follows Tree.observes tree (Path.prepend (skipped ++ [matched]) rightTail) :=
    split.symm ▸ follows
  obtain ⟨cut, steps, followsRight⟩ := Follows.split_prefix followsPrefix
  obtain ⟨residual, sourceSteps, prunedResidual⟩ := pruned.back_followTrace steps
  exact ⟨matched, skipped, rightTail, residual, cut, compared, legal,
    sourceSteps, prunedResidual, followsRight, continues⟩

/-- Invert one selected output against an arbitrary SI pruning of its
supertype. Matching yields a finite prefix of legal overtaken actions and
a SISO witness for the continuation. Earlier output choices can depend on
the selected label. -/
theorem AsyncSubSubsort.invert_send {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {source next : A} {reference : B} {peer : Role} {label : Label} {sorts : List SortName}
    {leftTree rightTree : BranchTree} (typed : AsyncSubSubsort subsort left right source reference)
    (sends : ObservedStep left .send peer label sorts source next)
    (prunedNext : Prunes .send left next leftTree) (prunedReference : Prunes .receive right reference rightTree) :
    ∃ (matched : Act) (skipped : List Act) (leftTail rightTail : Linear) (residual : B) (rightResidual : BranchTree),
      (⟨.send, peer, label, sorts⟩ : Act).Subsort subsort matched ∧
      (∀ prior ∈ skipped, (⟨.send, peer, label, sorts⟩ : Act).CanOvertake prior) ∧
      FollowTrace right (skipped ++ [matched]) reference residual ∧
      Prunes .receive right residual rightResidual ∧
      Follows Tree.observes rightResidual rightTail ∧ Follows Tree.observes leftTree leftTail ∧
      RefinesSubsort subsort leftTail (.prepend skipped rightTail) := by
  obtain ⟨first, last, followsSelected, followsReference, related⟩ :=
    typed _ (Prunes.select_head sends prunedNext) rightTree prunedReference
  obtain ⟨leftTail, rfl, followsLeft⟩ := Follows.singleton_head Tree.observes_functional (Tree.head_graft _) followsSelected
  obtain ⟨matched, skipped, rightTail, residual, cut, compared, legal, sourceSteps,
    prunedResidual, followsRight, continues⟩ := related.reference_steps subsort prunedReference followsReference
  exact ⟨matched, skipped, leftTail, rightTail, residual, cut, compared, legal,
    sourceSteps, prunedResidual, followsRight, followsLeft, continues⟩

/-- An SI pruning of the reference selects a matching input from the
subtype's exposed input menu. The prefix crosses only receives from other
peers, and the paths retain the SISO continuation comparison. -/
theorem AsyncSubSubsort.invert_receive {left : Observe Role Label SortName A}
    {right : Observe Role Label SortName B} (functional : left.Functional)
    {source : A} {reference : B} {peer : Role} {first : Alternative Label SortName A}
    {rest : List (Alternative Label SortName A)} {leftTree rightTree : BranchTree}
    (typed : AsyncSubSubsort subsort left right source reference)
    (receives : left source (.choice .receive peer first rest))
    (prunedLeft : Prunes .send left source leftTree) (prunedReference : Prunes .receive right reference rightTree) :
    ∃ (chosen : Alternative Label SortName A) (matched : Act) (skipped : List Act)
      (leftTail rightTail : Linear) (residual : B) (leftResidual rightResidual : BranchTree),
      chosen ∈ first :: rest ∧
      (⟨.receive, peer, chosen.label, chosen.sorts⟩ : Act).Subsort subsort matched ∧
      (∀ prior ∈ skipped, (⟨.receive, peer, chosen.label, chosen.sorts⟩ : Act).CanOvertake prior) ∧
      FollowTrace right (skipped ++ [matched]) reference residual ∧
      Prunes .send left chosen.next leftResidual ∧ Prunes .receive right residual rightResidual ∧
      Follows Tree.observes leftResidual leftTail ∧ Follows Tree.observes rightResidual rightTail ∧
      RefinesSubsort subsort leftTail (.prepend skipped rightTail) := by
  obtain ⟨p, q, followsLeft, followsRight, refines⟩ := typed _ prunedLeft _ prunedReference
  rcases (Follows.eq_1 _ _ _).mp followsLeft with ⟨empty, _⟩ | ⟨action, after, head, moved, followsTail⟩
  · have followsSource := prunedLeft.source_path followsLeft
    rcases (Follows.eq_1 _ _ _).mp followsSource with ⟨_, ended⟩ | ⟨_, _, present, _⟩
    · cases functional receives ended
    · rw [empty] at present
      cases present
  · obtain ⟨chosen, actual, prunedResidual⟩ := prunedLeft.back_step moved
    rcases action with ⟨direction, sender, label, sorts⟩
    obtain ⟨headView, viewed, selected⟩ := actual
    obtain rfl := functional viewed receives
    cases selected with
    | choose member =>
      rw [Path.eq_cons head] at refines
      obtain ⟨matched, skipped, rightTail, residual, cut, compared, legal, walked,
        rightPruning, rightContinues, continues⟩ := refines.reference_steps subsort prunedReference followsRight
      exact ⟨⟨label, sorts, chosen⟩, matched, skipped, p.tail, rightTail, residual, after, cut,
        member, compared, legal, walked, prunedResidual, rightPruning, followsTail, rightContinues, continues⟩

end Mpst.Scoped.Local.Async
