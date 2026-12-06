import Mpst.Process.Characteristic
import Mpst.Scoped.AsyncSubtyping
import Mpst.Scoped.Guards

namespace Mpst.Process

open Scoped.Local.Async (Action Path)

variable {Role Label SortName : Type} {Value : SortName → Type}

local notation "P" => Proc Role Label Value 0
local notation "L" => Scoped.Local Role Label SortName 0
local notation "A" => Action Role Label SortName
local notation "Trace" => Path A

/-- Forget concrete values while preserving an endpoint action's payload signature. -/
def LocalAction.toAsyncAction (action : LocalAction Role Label Value) : A :=
  ⟨action.1, action.2.1, action.2.2.label, action.2.2.sorts⟩

/-- A path gives the concrete actions of a program up to value erasure.
A finite path ends with a terminating program. -/
def ExecutesPath (program : P) (path : Trace) : Prop :=
  (path.atIndex 0 = none ∧ Terminates program) ∨
    ∃ (action : LocalAction Role Label Value) (next : P),
      path.atIndex 0 = some action.toAsyncAction ∧ LocalAction.processStep action program next ∧
        ExecutesPath next path.tail
coinductive_fixpoint monotonicity by
  intro first last implies program path
  rintro (ended | ⟨action, next, head, step, continues⟩)
  · exact .inl ended
  · exact .inr ⟨action, next, head, step, implies _ _ continues⟩

/-- Every action on an executed path satisfies the guard predicate of a
type implemented by the initial program. -/
theorem ExecutesPath.allGuards {program : P} {path : Trace} {type : L}
    {allowed : Direction × Role → Prop} (executed : ExecutesPath program path)
    (typed : Typed program type) (guards : type.AllGuards allowed)
    {index : Nat} {action : A} (seen : path.atIndex index = some action) :
    allowed (action.direction, action.peer) := by
  induction index generalizing program path type with
  | zero =>
    rcases (ExecutesPath.eq_1 _ _).mp executed with ⟨ended, _⟩ | ⟨concrete, next, head, move, _⟩
    · rw [ended] at seen
      cases seen
    · obtain rfl := Option.some.inj (seen.symm.trans head)
      obtain ⟨_, step, _⟩ := Step.preservation move typed
      exact (step.allGuards guards).1
  | succ index ih =>
    rcases (ExecutesPath.eq_1 _ _).mp executed with ⟨ended, _⟩ | ⟨_, next, _, move, continues⟩
    · rw [Path.eq_end ended] at seen
      cases seen
    · obtain ⟨_, step, nextTyped⟩ := Step.preservation move typed
      exact ih continues nextTyped (step.allGuards guards).2 seen

end Mpst.Process
