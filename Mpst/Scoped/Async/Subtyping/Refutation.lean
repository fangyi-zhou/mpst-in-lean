import Mpst.Scoped.Async.Subtyping.Decomposition

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

theorem Path.cons_injective {first other : A} {rest remaining : Path A}
    (same : Path.cons first rest = Path.cons other remaining) :
    first = other ∧ rest = remaining :=
  ⟨Option.some.inj (congrArg (·.atIndex 0) same), by simpa using congrArg Path.tail same⟩

theorem Action.cannot_overtake_itself (action : Act) : ¬ action.CanOvertake action := by
  cases side : action.direction <;> simp [Action.CanOvertake, side]

def Action.StopsAt (action : Act) (path : Linear) : Prop :=
  ∀ first, path.atIndex 0 = some first → ¬ action.CanOvertake first

theorem Action.stops_at_end (action : Act) : action.StopsAt .end := by
  intro first exposed
  cases exposed

theorem Action.stops_at_cons {action first : Act} {next : Linear} (cannot : ¬ action.CanOvertake first) :
    action.StopsAt (.cons first next) := by
  intro other exposed
  obtain rfl := Option.some.inj exposed
  exact cannot

theorem Path.stopped_prefix_unique (action : Act)
    {skipped other : List Act} {first last : Linear}
    (legal : ∀ prior ∈ skipped, action.CanOvertake prior)
    (otherLegal : ∀ prior ∈ other, action.CanOvertake prior)
    (firstStopped : action.StopsAt first) (lastStopped : action.StopsAt last)
    (same : Path.prepend skipped first = Path.prepend other last) :
    skipped = other ∧ first = last := by
  induction skipped generalizing other with
  | nil =>
    cases other with
    | nil => exact ⟨rfl, same⟩
    | cons crossing rest =>
      have head : first.atIndex 0 = some crossing := congrArg (·.atIndex 0) same
      exact (firstStopped crossing head (otherLegal _ List.mem_cons_self)).elim
  | cons crossing rest ih =>
    cases other with
    | nil =>
      have head : last.atIndex 0 = some crossing := (congrArg (·.atIndex 0) same).symm
      exact (lastStopped crossing head (legal _ List.mem_cons_self)).elim
    | cons next remainder =>
      obtain ⟨rfl, equal⟩ := Path.cons_injective same
      obtain ⟨rfl, sameTail⟩ := ih (fun prior present => legal prior (List.mem_cons_of_mem _ present))
        (fun prior present => otherLegal prior (List.mem_cons_of_mem _ present)) equal
      exact ⟨rfl, sameTail⟩

/-- With FIFO ordering, a match cannot skip another occurrence of the same
action. A legal factorization at the matching action is unique. -/
theorem Path.matching_prefix_unique (action : Act)
    {before otherBefore : List Act} {after otherAfter : Linear}
    (leftLegal : ∀ prior ∈ before, action.CanOvertake prior)
    (rightLegal : ∀ prior ∈ otherBefore, action.CanOvertake prior)
    (same : Path.prepend before (.cons action after) = Path.prepend otherBefore (.cons action otherAfter)) :
    before = otherBefore ∧ after = otherAfter := by
  obtain ⟨prefixes, remainders⟩ := Path.stopped_prefix_unique action leftLegal rightLegal
    (Action.stops_at_cons action.cannot_overtake_itself) (Action.stops_at_cons action.cannot_overtake_itself) same
  exact ⟨prefixes, (Path.cons_injective remainders).2⟩

namespace Refinement

theorem Rule.match_of_cons {related : Linear → Linear → Prop}
    {action : Act} {left right : Linear} (move : Rule related (.cons action left) right) :
    ∃ skipped rest,
      right = Path.prepend skipped (.cons action rest) ∧
      (∀ prior ∈ skipped, action.CanOvertake prior) ∧
      (skipped ≠ [] → SameActions left (.prepend skipped rest)) ∧
      related left (.prepend skipped rest) := by
  generalize first : Path.cons action left = initial at move
  cases move with
  | «end» =>
    have impossible : some action = none := congrArg (·.atIndex 0) first
    cases impossible
  | matchAction other skipped before after legal keeps next =>
    obtain ⟨rfl, rfl⟩ := Path.cons_injective first
    exact ⟨skipped, after, rfl, legal, keeps, next⟩

end Refinement

/-- A finite refutation eventually reaches a pair with no refinement rule.
Earlier rules give forced residual pairs, so one such derivation suffices. -/
inductive Refutes : Linear → Linear → Prop where
  | blocked {left right} : ¬ Refinement.Rule (fun _ _ => True) left right → Refutes left right
  | advance (action : Act) (skipped : List Act) (left right : Linear) :
      (∀ prior ∈ skipped, action.CanOvertake prior) →
      (skipped ≠ [] → SameActions left (.prepend skipped right)) →
      Refutes left (.prepend skipped right) →
      Refutes (.cons action left) (.prepend skipped (.cons action right))

theorem Refutes.not_refines {left right : Linear} (failed : Refutes left right) : ¬ Refines left right := by
  induction failed with
  | blocked blocked =>
    exact fun related => blocked (related.step.mono (fun _ => trivial))
  | advance action skipped left right legal _ _ ih =>
    intro related
    obtain ⟨other, rest, equal, otherLegal, _, next⟩ := related.step.match_of_cons
    obtain ⟨rfl, rfl⟩ := Path.matching_prefix_unique action legal otherLegal equal
    exact ih next

private theorem refines_of_no_refutation {left right : Linear} (clear : ¬ Refutes left right) :
    Refines left right := by
  apply Refines.coinduct (fun first last => ¬ Refutes first last) ?_ left right clear
  intro first last clear
  have rule : Refinement.Rule (fun _ _ => True) first last :=
    Classical.byContradiction (fun absent => clear (.blocked absent))
  cases rule with
  | «end» => exact .end
  | matchAction action skipped left right legal keeps _ =>
    exact .matchAction action skipped left right legal keeps (fun failed => clear
      (.advance action skipped left right legal keeps failed))

theorem not_refines_iff_refutes {left right : Linear} : ¬ Refines left right ↔ Refutes left right :=
  ⟨fun rejected => Classical.byContradiction (fun clear => rejected (refines_of_no_refutation clear)),
    Refutes.not_refines⟩

/-- A failed subtype comparison has two pruned trees such that every pair
of maximal paths has a finite refusal of the SISO rules. -/
theorem AsyncSub.not_iff_path_refutations {left : Observe Role Label SortName A}
    {B : Type} {right : Observe Role Label SortName B} {a : A} {b : B} :
    ¬ AsyncSub left right a b ↔
      ∃ outputTree, Prunes .send left a outputTree ∧
        ∃ inputTree, Prunes .receive right b inputTree ∧
          ∀ first last, Follows Tree.observes outputTree first → Follows Tree.observes inputTree last →
            Refutes first last := by
  rw [AsyncSub.not_iff]
  simp only [not_refines_iff_refutes]

end Mpst.Scoped.Local.Async
