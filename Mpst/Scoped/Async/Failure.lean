import Mpst.Scoped.Async.Subtyping.Refutation

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

private theorem scan_to_barrier (action : Act) (path : Linear) (index : Nat)
    (exhausted : path.atIndex index = none ∨
      ∃ first, path.atIndex index = some first ∧ ¬ action.CanOvertake first) :
    ∃ skipped rest, path = Path.prepend skipped rest ∧
      (∀ prior ∈ skipped, action.CanOvertake prior) ∧ action.StopsAt rest := by
  induction index generalizing path with
  | zero =>
    rcases exhausted with ended | ⟨first, exposed, cannot⟩
    · rw [Path.eq_end ended]
      exact ⟨[], .end, rfl, by simp, Action.stops_at_end action⟩
    · rw [Path.eq_cons exposed]
      exact ⟨[], _, rfl, by simp, Action.stops_at_cons cannot⟩
  | succ index ih =>
    cases exposed : path.atIndex 0 with
    | none => exact ⟨[], .end, Path.eq_end exposed, by simp, Action.stops_at_end action⟩
    | some first =>
      by_cases allowed : action.CanOvertake first
      · have exhaustedTail : path.tail.atIndex index = none ∨
            ∃ next, path.tail.atIndex index = some next ∧ ¬ action.CanOvertake next := exhausted
        obtain ⟨skipped, rest, later, legal, stopped⟩ := ih path.tail exhaustedTail
        refine ⟨first :: skipped, rest, ?_, ?_, stopped⟩
        · exact (Path.eq_cons exposed).trans (congrArg (Path.cons first) later)
        · intro prior member
          rcases List.mem_cons.mp member with rfl | farther
          · exact allowed
          · exact legal prior farther
      · exact ⟨[], _, Path.eq_cons exposed, by simp, Action.stops_at_cons (next := path.tail) allowed⟩

private theorem at_skipped_length (skipped : List Act) (first : Act) (rest : Linear) :
    (Path.prepend skipped (.cons first rest)).atIndex skipped.length = some first := by
  induction skipped with
  | nil => rfl
  | cons prior skipped ih => exact ih

/-- The terminal causes of failed linear-path refinement. A match can run
past the end, be blocked by another action, be absent along an infinite
permitted prefix, or lose a continuation action. Ending on the left
also fails if the right has a pending action. -/
inductive TerminalFailure : Linear → Linear → Prop where
  | leftEnded (action : Act) (right : Linear) : TerminalFailure .end (.cons action right)
  | rightEnded (action : Act) (left : Linear) (skipped : List Act) :
      (∀ prior ∈ skipped, action.CanOvertake prior) →
      TerminalFailure (.cons action left) (.prepend skipped .end)
  | barrier (action obstruction : Act) (left right : Linear) (skipped : List Act) :
      (∀ prior ∈ skipped, action.CanOvertake prior) → ¬ action.CanOvertake obstruction →
      obstruction ≠ action →
      TerminalFailure (.cons action left) (.prepend skipped (.cons obstruction right))
  | absent (action : Act) (left right : Linear) :
      (∀ index, ∃ prior, right.atIndex index = some prior ∧ action.CanOvertake prior) →
      TerminalFailure (.cons action left) right
  | lostAction (action : Act) (left right : Linear) (skipped : List Act) :
      (∀ prior ∈ skipped, action.CanOvertake prior) → skipped ≠ [] →
      ¬ SameActions left (.prepend skipped right) →
      TerminalFailure (.cons action left) (.prepend skipped (.cons action right))

theorem TerminalFailure.no_rule {left right : Linear} (failed : TerminalFailure left right) :
    ¬ Refinement.Rule (fun _ _ => True) left right := by
  intro rule
  cases failed with
  | leftEnded action right =>
    generalize first : Path.end = left at rule
    generalize last : Path.cons action right = pending at rule
    cases rule with
    | «end» =>
      have impossible : some action = none := congrArg (·.atIndex 0) last
      cases impossible
    | matchAction other skipped before after legal keeps next =>
      have impossible : none = some other := congrArg (·.atIndex 0) first
      cases impossible
  | rightEnded action left skipped legal =>
    obtain ⟨other, rest, same, otherLegal, _, _⟩ := rule.match_of_cons
    obtain ⟨_, stopped⟩ := Path.stopped_prefix_unique action legal otherLegal
      (Action.stops_at_end action) (Action.stops_at_cons action.cannot_overtake_itself) same
    have impossible : none = some action := congrArg (·.atIndex 0) stopped
    cases impossible
  | barrier action obstruction left right skipped legal cannot different =>
    obtain ⟨other, rest, same, otherLegal, _, _⟩ := rule.match_of_cons
    obtain ⟨_, stopped⟩ := Path.stopped_prefix_unique action legal otherLegal
      (Action.stops_at_cons cannot) (Action.stops_at_cons action.cannot_overtake_itself) same
    exact different (Path.cons_injective stopped).1
  | absent action left right all =>
    obtain ⟨skipped, rest, same, _, _, _⟩ := rule.match_of_cons
    obtain ⟨prior, present, can⟩ := all skipped.length
    rw [same, at_skipped_length] at present
    obtain rfl := Option.some.inj present
    exact action.cannot_overtake_itself can
  | lostAction action left right skipped legal nonempty changes =>
    obtain ⟨other, rest, same, otherLegal, keeps, _⟩ := rule.match_of_cons
    obtain ⟨rfl, rfl⟩ := Path.matching_prefix_unique action legal otherLegal same
    exact changes (keeps nonempty)

theorem TerminalFailure.of_no_rule {left right : Linear}
    (noRule : ¬ Refinement.Rule (fun _ _ => True) left right) : TerminalFailure left right := by
  classical
  cases first : left.atIndex 0 with
  | none =>
    rw [Path.eq_end first] at noRule ⊢
    cases last : right.atIndex 0 with
    | none =>
      rw [Path.eq_end last] at noRule
      exact (noRule .end).elim
    | some action => rw [Path.eq_cons last]; exact .leftEnded _ _
  | some action =>
    rw [Path.eq_cons first] at noRule ⊢
    by_cases stops : ∃ i, right.atIndex i = none ∨
        ∃ prior, right.atIndex i = some prior ∧ ¬ action.CanOvertake prior
    · obtain ⟨i, whereStops⟩ := stops
      obtain ⟨skipped, rest, equal, legal, stopped⟩ := scan_to_barrier action right i whereStops
      rw [equal] at noRule ⊢
      cases last : rest.atIndex 0 with
      | none => rw [Path.eq_end last]; exact .rightEnded _ _ _ legal
      | some obstruction =>
        have cannot := stopped obstruction last
        rw [Path.eq_cons last] at noRule ⊢
        by_cases same : obstruction = action
        · subst obstruction
          apply TerminalFailure.lostAction _ _ _ _ legal
          · intro empty
            subst skipped
            exact noRule (.matchAction action [] left.tail rest.tail (by simp) (by simp) trivial)
          · intro sameActions
            exact noRule (.matchAction action skipped left.tail rest.tail legal (fun _ => sameActions) trivial)
        · exact .barrier _ _ _ _ _ legal cannot same
    · apply TerminalFailure.absent
      intro index
      cases later : right.atIndex index with
      | none => exact (stops ⟨index, .inl later⟩).elim
      | some prior =>
        refine ⟨prior, rfl, ?_⟩
        exact Classical.byContradiction (fun illegal => stops ⟨index, .inr ⟨prior, later, illegal⟩⟩)

theorem terminalFailure_iff_no_rule {left right : Linear} :
    TerminalFailure left right ↔ ¬ Refinement.Rule (fun _ _ => True) left right :=
  ⟨TerminalFailure.no_rule, TerminalFailure.of_no_rule⟩

end Mpst.Scoped.Local.Async
