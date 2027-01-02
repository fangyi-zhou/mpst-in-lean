import Mpst.Scoped.Async.Failure

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act

namespace Path

/-- Every direction and peer occurring in the first path occurs in the second. -/
def ActionSubset (candidate witness : Linear) : Prop :=
  ∀ direction peer, candidate.Occurs (fun a => a.direction = direction ∧ a.peer = peer) →
    witness.Occurs (fun a => a.direction = direction ∧ a.peer = peer)

/-- Preserve the first `depth` observations exactly and omit from the new
suffix every direction and peer absent from the witness suffix. -/
def Restricts : Nat → Linear → Linear → Prop
  | 0, witness, candidate => candidate.ActionSubset witness
  | depth + 1, witness, candidate =>
    candidate.atIndex 0 = witness.atIndex 0 ∧ Restricts depth witness.tail candidate.tail

private theorem ActionSubset.eq_end {candidate : Linear} (subset : candidate.ActionSubset .end) :
    candidate = .end := by
  apply Path.eq_end
  cases first : candidate.atIndex 0 with
  | none => rfl
  | some act =>
    obtain ⟨index, _, present, _⟩ := subset act.direction act.peer ⟨0, act, first, rfl, rfl⟩
    cases present

theorem Restricts.actionSubset {depth : Nat} {witness candidate : Linear}
    (restricts : Restricts depth witness candidate) : candidate.ActionSubset witness := by
  induction depth generalizing witness candidate with
  | zero => exact restricts
  | succ depth ih =>
    obtain ⟨head, suffix⟩ := restricts
    cases first : witness.atIndex 0 with
    | none =>
      rw [Path.eq_end first, Path.eq_end (head.trans first)]
      exact fun _ _ occurs => occurs
    | some action =>
      have narrower := ih suffix
      rw [Path.eq_cons first, Path.eq_cons (head.trans first)] at narrower ⊢
      simp only [Path.cons_tail] at narrower
      intro dir peer present
      simp only [Path.occurs_cons] at present ⊢
      exact present.imp id (narrower dir peer)

private theorem Restricts.weaken {depth : Nat} {witness candidate : Linear}
    (restricts : Restricts (depth + 1) witness candidate) : Restricts depth witness candidate := by
  induction depth generalizing witness candidate with
  | zero => exact restricts.actionSubset
  | succ depth ih => exact ⟨restricts.1, ih restricts.2⟩

theorem Restricts.of_le {low high : Nat} {witness candidate : Linear}
    (restricts : Restricts high witness candidate) (le : low ≤ high) :
    Restricts low witness candidate := by
  induction le with
  | refl => exact restricts
  | step _ ih => exact ih restricts.weaken

private theorem Restricts.prepend {depth : Nat} {witness candidate : Linear}
    (restricts : Restricts depth witness candidate) (segment : List Act) :
    Restricts depth (Path.prepend segment witness) (Path.prepend segment candidate) := by
  induction segment generalizing depth with
  | nil => exact restricts
  | cons act rest ih =>
    cases depth with
    | zero =>
      have narrower := ih (depth := 0) restricts
      intro dir peer present
      simp only [Path.prepend_cons, Path.occurs_cons] at present ⊢
      exact present.imp id (narrower dir peer)
    | succ depth => exact ⟨rfl, by simpa only [Path.prepend_cons, Path.cons_tail] using ih restricts.weaken⟩

private theorem Restricts.split {depth : Nat} {witness candidate : Linear} (segment : List Act)
    (restricts : Restricts (segment.length + depth) (Path.prepend segment witness) candidate) :
    ∃ suffix, candidate = Path.prepend segment suffix ∧ Restricts depth witness suffix := by
  induction segment generalizing candidate with
  | nil => exact ⟨candidate, rfl, by simpa only [List.length_nil, Nat.zero_add, Path.prepend_nil] using restricts⟩
  | cons act rest ih =>
    have agreement : Restricts (rest.length + depth + 1) (.cons act (.prepend rest witness)) candidate := by
      simpa only [List.length_cons, Nat.succ_add, Path.prepend_cons] using restricts
    have head : candidate.atIndex 0 = some act := agreement.1
    have later : Restricts (rest.length + depth) (.prepend rest witness) candidate.tail := by
      simpa only [Path.cons_tail] using agreement.2
    obtain ⟨suffix, decomposition, still⟩ := ih later
    exact ⟨suffix, (Path.eq_cons head).trans (congrArg (Path.cons act) decomposition), still⟩

private theorem Restricts.atIndex {index : Nat} {witness candidate : Linear}
    (restricts : Restricts (index + 1) witness candidate) :
    candidate.atIndex index = witness.atIndex index := by
  induction index generalizing witness candidate with
  | zero => exact restricts.1
  | succ index ih => exact ih restricts.2

end Path

private theorem not_sameActions_of_restrictions {left right : Linear} (different : ¬ SameActions left right) :
    ∃ leftDepth rightDepth, ∀ first last,
      Path.Restricts leftDepth left first → Path.Restricts rightDepth right last → ¬ SameActions first last := by
  classical
  obtain ⟨dir, different⟩ := Classical.not_forall.mp different
  obtain ⟨peer, different⟩ := Classical.not_forall.mp different
  let key (a : Act) := a.direction = dir ∧ a.peer = peer
  by_cases onLeft : left.Occurs key
  · have absent : ¬ right.Occurs key := fun onRight => different ⟨fun _ => onRight, fun _ => onLeft⟩
    obtain ⟨index, action, present, same⟩ := onLeft
    refine ⟨index + 1, 0, fun first last keeps narrows agrees => absent (narrows dir peer ?_)⟩
    exact (agrees dir peer).mp ⟨index, action, keeps.atIndex.trans present, same⟩
  · have onRight : right.Occurs key := Classical.byContradiction
      (fun absent => different ⟨fun occurs => (onLeft occurs).elim, fun occurs => (absent occurs).elim⟩)
    obtain ⟨index, action, present, same⟩ := onRight
    refine ⟨0, index + 1, fun first last narrows keeps agrees => onLeft (narrows dir peer ?_)⟩
    exact (agrees dir peer).mpr ⟨index, action, keeps.atIndex.trans present, same⟩

private theorem restricts_after_match {action : Act} {skipped : List Act}
    {left right first last : Linear} {leftDepth rightDepth : Nat}
    (legal : ∀ prior ∈ skipped, action.CanOvertake prior)
    (leftRestriction : Path.Restricts (leftDepth + 1) (.cons action left) first)
    (rightRestriction : Path.Restricts (skipped.length + (rightDepth + 1))
      (.prepend skipped (.cons action right)) last)
    (refines : Refines first last) :
    ∃ firstTail lastTail,
      Path.Restricts leftDepth left firstTail ∧ Path.Restricts rightDepth (.prepend skipped right) lastTail ∧
      (skipped ≠ [] → SameActions firstTail lastTail) ∧ Refines firstTail lastTail := by
  have firstHead : first.atIndex 0 = some action := leftRestriction.1
  obtain ⟨lastTail, rfl, remain⟩ := Path.Restricts.split skipped rightRestriction
  have lastHead : lastTail.atIndex 0 = some action := remain.1
  rw [Path.eq_cons firstHead, Path.eq_cons lastHead] at refines
  obtain ⟨other, rest, equal, permitted, keeps, next⟩ := refines.step.match_of_cons
  obtain ⟨rfl, rfl⟩ := Path.matching_prefix_unique action legal permitted equal
  have leftTailRestriction : Path.Restricts leftDepth left first.tail := by
    simpa only [Path.cons_tail] using leftRestriction.2
  have rightTailRestriction : Path.Restricts rightDepth right lastTail.tail := by
    simpa only [Path.cons_tail] using remain.2
  exact ⟨_, _, leftTailRestriction, rightTailRestriction.prepend skipped, keeps, next⟩

/-- A terminal failure persists under exact agreement up to suitable finite
depths and under omission of action keys from the remaining suffixes. -/
theorem TerminalFailure.exists_restrictions {left right : Linear} (failed : TerminalFailure left right) :
    ∃ leftDepth rightDepth, ∀ first last,
      Path.Restricts leftDepth left first → Path.Restricts rightDepth right last → ¬ Refines first last := by
  cases failed with
  | leftEnded action right =>
    refine ⟨0, 1, fun first last leftRestriction rightRestriction => ?_⟩
    have head : last.atIndex 0 = some action := rightRestriction.1
    rw [Path.ActionSubset.eq_end leftRestriction, Path.eq_cons head]
    exact fun refines => (TerminalFailure.leftEnded _ _).no_rule (refines.step.mono (fun _ => trivial))
  | rightEnded action left skipped legal =>
    refine ⟨1, skipped.length, fun first last leftRestriction rightRestriction => ?_⟩
    have head : first.atIndex 0 = some action := leftRestriction.1
    obtain ⟨lastTail, rfl, remain⟩ := Path.Restricts.split skipped (depth := 0) rightRestriction
    rw [Path.eq_cons head, Path.ActionSubset.eq_end remain]
    exact fun refines => (TerminalFailure.rightEnded _ _ _ legal).no_rule (refines.step.mono (fun _ => trivial))
  | barrier action obstruction left right skipped legal cannot different =>
    refine ⟨1, skipped.length + 1, fun first last leftRestriction rightRestriction => ?_⟩
    have head : first.atIndex 0 = some action := leftRestriction.1
    obtain ⟨lastTail, rfl, remain⟩ := Path.Restricts.split skipped rightRestriction
    have lastHead : lastTail.atIndex 0 = some obstruction := remain.1
    rw [Path.eq_cons head, Path.eq_cons lastHead]
    exact fun refines => (TerminalFailure.barrier _ _ _ _ _ legal cannot different).no_rule
      (refines.step.mono (fun _ => trivial))
  | absent action left right all =>
    refine ⟨1, 0, fun first last leftRestriction rightRestriction refines => ?_⟩
    have head : first.atIndex 0 = some action := leftRestriction.1
    rw [Path.eq_cons head] at refines
    obtain ⟨skipped, after, equal, _, _, _⟩ := refines.step.match_of_cons
    have occurs : last.Occurs (fun a => a.direction = action.direction ∧ a.peer = action.peer) := by
      rw [equal, Path.occurs_prepend, Path.occurs_cons]
      exact .inr (.inl ⟨rfl, rfl⟩)
    obtain ⟨index, other, observed, direction, peer⟩ := rightRestriction action.direction action.peer occurs
    obtain ⟨prior, present, permitted⟩ := all index
    obtain rfl := Option.some.inj (observed.symm.trans present)
    apply action.cannot_overtake_itself
    simpa only [Action.CanOvertake, direction, peer] using permitted
  | lostAction action left right skipped legal nonempty different =>
    obtain ⟨ld, rd, stayDifferent⟩ := not_sameActions_of_restrictions different
    refine ⟨ld + 1, skipped.length + (rd + 1), fun first last leftRestriction rightRestriction refines => ?_⟩
    obtain ⟨_, _, leftTail, rightTail, keeps, _⟩ :=
      restricts_after_match legal leftRestriction rightRestriction refines
    exact stayDifferent _ _ leftTail rightTail (keeps nonempty)

/-- Every failed linear refinement has a finite prefix certificate, with
action-absence constraints on the residuals at the two cuts. -/
theorem Refutes.exists_restrictions {left right : Linear} (failed : Refutes left right) :
    ∃ leftDepth rightDepth, ∀ first last,
      Path.Restricts leftDepth left first → Path.Restricts rightDepth right last → ¬ Refines first last := by
  induction failed with
  | blocked noRule => exact (TerminalFailure.of_no_rule noRule).exists_restrictions
  | advance action skipped left right legal _ _ ih =>
    obtain ⟨ld, rd, remains⟩ := ih
    refine ⟨ld + 1, skipped.length + (rd + 1), fun first last leftRestriction rightRestriction refines => ?_⟩
    obtain ⟨_, _, leftTail, rightTail, _, next⟩ :=
      restricts_after_match legal leftRestriction rightRestriction refines
    exact remains _ _ leftTail rightTail next

end Mpst.Scoped.Local.Async
