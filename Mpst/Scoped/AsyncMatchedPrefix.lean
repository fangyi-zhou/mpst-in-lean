import Mpst.Scoped.AsyncFailure

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act

namespace Refinement

/-- Perform the selected actions in order, removing their matching
occurrences from the tester trace and retaining the unmatched actions. -/
inductive MatchesPrefix : List Act → List Act → List Act → Prop where
  | empty (tested : List Act) : MatchesPrefix [] tested tested
  | advance (action : Act) (skipped later : List Act) {performed pending : List Act} :
      (∀ prior ∈ skipped, action.CanOvertake prior) →
      MatchesPrefix performed (skipped ++ later) pending →
      MatchesPrefix (action :: performed) (skipped ++ action :: later) pending

theorem MatchesPrefix.append_tested {performed tested pending : List Act}
    (matched : MatchesPrefix performed tested pending) (extra : List Act) :
    MatchesPrefix performed (tested ++ extra) (pending ++ extra) := by
  induction matched with
  | empty => exact .empty _
  | advance action skipped later legal _ ih =>
    simpa only [List.append_assoc, List.cons_append] using
      MatchesPrefix.advance action skipped (later ++ extra) legal (by simpa only [List.append_assoc] using ih)

/-- An unmatched output separates the tested trace into earlier rounds
and later actions. Any selected later action has to be a send to a
different peer. It can be supplied without running the later rounds. -/
theorem MatchesPrefix.before_unmatched_output {performed tested before after : List Act} {barrier : Act}
    (matched : MatchesPrefix performed tested (before ++ barrier :: after))
    (sends : barrier.direction = .send) :
    ∃ earlier later extra,
      tested = earlier ++ barrier :: later ∧ MatchesPrefix performed (earlier ++ extra) before ∧
      extra.Sublist performed ∧
      ∀ action ∈ extra, action.direction = .send ∧ action.peer ≠ barrier.peer := by
  generalize same : before ++ barrier :: after = pending at matched
  induction matched with
  | empty tested =>
    subst tested
    exact ⟨before, after, [], rfl, by simpa only [List.append_nil] using MatchesPrefix.empty before,
      List.Sublist.slnil, fun _ member => (List.not_mem_nil member).elim⟩
  | advance action skipped later legal _ ih =>
    obtain ⟨front, back, extra, split, replay, subset, admissible⟩ := ih same
    rcases List.append_eq_append_iff.mp split with ⟨between, rfl, tail⟩ | ⟨between, rfl, tail⟩
    · subst later
      refine ⟨skipped ++ action :: between, back, extra, ?_, ?_, subset.cons action, admissible⟩
      · simp [List.append_assoc]
      · have earlier : MatchesPrefix _ (skipped ++ between ++ extra) before := replay
        simpa only [List.append_assoc, List.cons_append] using
          (MatchesPrefix.advance action skipped (between ++ extra) legal
            (by simpa only [List.append_assoc] using earlier))
    · cases between with
      | nil =>
        simp only [List.append_nil, List.nil_append] at *
        subst later
        refine ⟨front ++ [action], back, extra, ?_, ?_, subset.cons action, admissible⟩
        · simp [List.append_assoc]
        · simpa only [List.append_assoc, List.singleton_append] using
            (MatchesPrefix.advance action front extra legal replay)
      | cons first middle =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj tail
        have occurs : barrier ∈ front ++ barrier :: middle :=
          List.mem_append_right _ List.mem_cons_self
        have allowed := legal barrier occurs
        have extraAllowed : action.direction = .send ∧ action.peer ≠ barrier.peer := by
          cases direction : action.direction <;>
            simp [Action.CanOvertake, direction, sends] at allowed ⊢
          exact allowed
        refine ⟨front, middle ++ action :: later, action :: extra, ?_, ?_, subset.cons_cons action, ?_⟩
        · simp [List.append_assoc]
        · exact .advance action front extra
            (fun act member => legal act (List.mem_append_left _ member)) replay
        · intro act member
          rcases List.mem_cons.mp member with rfl | rest
          · exact extraAllowed
          · exact admissible act rest

end Refinement

private theorem compare_prepended {left right : List A} {first last : Path A}
    (same : Path.prepend left first = Path.prepend right last) :
    (∃ extra, right = left ++ extra ∧ first = Path.prepend extra last) ∨
      (∃ extra, left = right ++ extra ∧ last = Path.prepend extra first) := by
  induction left generalizing right with
  | nil => exact .inl ⟨right, rfl, same⟩
  | cons action left ih =>
    cases right with
    | nil => exact .inr ⟨action :: left, rfl, same.symm⟩
    | cons other right =>
      obtain ⟨rfl, continuation⟩ := Path.cons_injective same
      rcases ih continuation with ⟨extra, rfl, suffix⟩ | ⟨extra, extended, suffix⟩
      · exact .inl ⟨extra, rfl, suffix⟩
      · exact .inr ⟨extra, congrArg (action :: ·) extended, suffix⟩

private theorem advance_prefix_match {action : Act} {skipped performed tested pending : List Act}
    {before after : Linear} {continues : Linear → Prop}
    (legal : ∀ other ∈ skipped, action.CanOvertake other)
    (same : Path.prepend skipped before = Path.prepend tested after)
    (matched : Refinement.MatchesPrefix performed tested pending)
    (continuation : continues (Path.prepend pending after)) :
    ∃ nextTested nextPending tail,
      Path.prepend skipped (.cons action before) = Path.prepend nextTested tail ∧
      Refinement.MatchesPrefix (action :: performed) nextTested nextPending ∧
      continues (Path.prepend nextPending tail) := by
  rcases compare_prepended same with ⟨extra, rfl, rightSuffix⟩ | ⟨extra, extended, rightSuffix⟩
  · refine ⟨skipped ++ action :: extra, pending, after, ?_,
      .advance action skipped extra legal matched, continuation⟩
    rw [rightSuffix, Path.prepend_append]
    rfl
  · have larger : Refinement.MatchesPrefix performed skipped (pending ++ extra) :=
      extended.symm ▸ matched.append_tested extra
    refine ⟨skipped ++ [action], pending ++ extra, before, ?_, ?_, ?_⟩
    · rw [Path.prepend_append]
      rfl
    · exact .advance action skipped [] legal (by simpa only [List.append_nil] using larger)
    · rw [Path.prepend_append, ← rightSuffix]
      exact continuation

/-- A finite refutation identifies a matched prefix and an explicit residual
tester path at the failure. Overtaken actions that have yet to match stay
ahead of the unused tester suffix. -/
theorem Refutes.exists_terminal_prefix {left right : Linear} (refutes : Refutes left right) :
    ∃ performed tested pending leftTail rightTail,
      left = Path.prepend performed leftTail ∧ right = Path.prepend tested rightTail ∧
      Refinement.MatchesPrefix performed tested pending ∧
      TerminalFailure leftTail (Path.prepend pending rightTail) := by
  induction refutes with
  | blocked noRule =>
    exact ⟨[], [], [], _, _, rfl, rfl, .empty [], TerminalFailure.of_no_rule noRule⟩
  | advance action skipped before after legal _ failed ih =>
    obtain ⟨performed, tested, pending, leftTail, rightTail, leftEq, rightEq, matched, terminal⟩ := ih
    obtain ⟨nextTested, nextPending, tail, outerEq, outerMatch, outerFailure⟩ :=
      advance_prefix_match (continues := TerminalFailure leftTail) legal rightEq matched terminal
    exact ⟨action :: performed, nextTested, nextPending, leftTail, tail,
      congrArg (Path.cons action) leftEq, outerEq, outerMatch, outerFailure⟩

/-- Matching a finite number of initial actions of an infinite or finite
refinement leaves a finite residual in front of an unexamined suffix. -/
theorem Refines.exists_prefix_match {performed : List Act} {leftTail right : Linear}
    (refines : Refines (Path.prepend performed leftTail) right) :
    ∃ tested pending rightTail,
      right = Path.prepend tested rightTail ∧ Refinement.MatchesPrefix performed tested pending ∧
      Refines leftTail (Path.prepend pending rightTail) := by
  induction performed generalizing right with
  | nil =>
    exact ⟨[], [], right, rfl, .empty [], refines⟩
  | cons action rest ih =>
    obtain ⟨skipped, tail, rfl, legal, _, residual⟩ := refines.step.match_of_cons
    obtain ⟨tested, pending, rightTail, rightEq, matched, continues⟩ := ih residual
    exact advance_prefix_match (continues := Refines leftTail) legal rightEq matched continues

private theorem eq_end_of_refined_by_end {right : Linear} (related : Refines .end right) :
    right = .end := by
  apply Path.eq_end
  cases head : right.atIndex 0 with
  | none => rfl
  | some action =>
    have present : right.Occurs (fun a => a.direction = action.direction ∧ a.peer = action.peer) :=
      ⟨0, action, head, rfl, rfl⟩
    obtain ⟨_, _, impossible, _⟩ := (related.sameActions action.direction action.peer).mpr present
    cases impossible

/-- A complete finite refinement matches all actions and leaves no residual. -/
theorem Refines.matches_finite {performed tested : List Act}
    (refines : Refines (Path.prepend performed .end) (Path.prepend tested .end)) :
    Refinement.MatchesPrefix performed tested [] := by
  obtain ⟨lookedAt, pending, tail, same, matched, residual⟩ := refines.exists_prefix_match
  have ended := eq_end_of_refined_by_end residual
  have empty : pending = [] := by
    cases pending with
    | nil => rfl
    | cons event rest =>
      have impossible : some event = (none : Option Act) := congrArg (·.atIndex 0) ended
      cases impossible
  subst pending
  change tail = .end at ended
  subst tail
  have sameList : lookedAt = tested := by
    rcases compare_prepended same with ⟨extra, extended, suffix⟩ | ⟨extra, extended, suffix⟩
    · cases extra with
      | nil => simpa using extended
      | cons event rest =>
        have impossible : (none : Option Act) = some event := congrArg (·.atIndex 0) suffix
        cases impossible
    · cases extra with
      | nil => simpa using extended.symm
      | cons event rest =>
        have impossible : (none : Option Act) = some event := congrArg (·.atIndex 0) suffix
        cases impossible
  rwa [sameList] at matched

end Mpst.Scoped.Local.Async
