import Mpst.Process.Characteristic
import Mpst.Scoped.AsyncPruningProperties

namespace Mpst.Process

open Scoped.Local.Async (Action Follows Path)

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

/-- A send commits the first action of every execution path and fixes
the process that executes the remaining path. -/
theorem ExecutesPath.starts_with_send {program after : P} {peer : Role} {message : Message Label Value}
    {path : Trace} (runs : ExecutesPath program path) (move : Step peer message .send program after) :
    path.atIndex 0 = some (LocalAction.toAsyncAction (.send, peer, message)) ∧ ExecutesPath after path.tail := by
  rcases (ExecutesPath.eq_1 _ _).mp runs with ⟨_, ended⟩ | ⟨⟨direction, otherPeer, actual⟩, next, head, first, tail⟩
  · cases ended.step_iff.mp move
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := move.send_deterministic rfl first
    exact ⟨head, tail⟩

/-- Executing a program gives a maximal path of every local type it implements. -/
theorem ExecutesPath.typed_follows {program : P} {path : Trace} {type : L}
    (executed : ExecutesPath program path) (typed : Typed program type) :
    Follows Scoped.Local.observes type path := by
  let related (type : L) (path : Trace) := ∃ program : P, Typed program type ∧ ExecutesPath program path
  apply Follows.coinduct Scoped.Local.observes related ?_ type path ⟨program, typed, executed⟩
  rintro _ _ ⟨_, typed, executed⟩
  rcases (ExecutesPath.eq_1 _ _).mp executed with ⟨ended, terminates⟩ | ⟨action, _, head, move, continues⟩
  · exact .inl ⟨ended, .end, terminates.exposes_end typed, rfl⟩
  · obtain ⟨_, step, keeps⟩ := Step.preservation move typed
    exact .inr ⟨action.toAsyncAction, _, head, Scoped.Local.observes_step_iff.mpr step, _, keeps, continues⟩

/-- Every action on an executed path satisfies the guard predicate of a
type implemented by the initial program. -/
theorem ExecutesPath.allGuards {program : P} {path : Trace} {type : L}
    {allowed : Direction × Role → Prop} (executed : ExecutesPath program path)
    (typed : Typed program type) (guards : type.AllGuards allowed)
    {index : Nat} {action : A} (seen : path.atIndex index = some action) :
    allowed (action.direction, action.peer) :=
  (executed.typed_follows typed).allGuards guards seen

end Mpst.Process
