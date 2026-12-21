import Mpst.Connection.Binding
import Mpst.Connection.Infer
import Mpst.Connection.Complete

namespace Mpst.Connection.Examples.Outer
open Choreography

def ab : Cfsm.Channel 3 := ⟨0, 1, by decide⟩
def bc : Cfsm.Channel 3 := ⟨1, 2, by decide⟩

/-- A sees the outer loop but has no action in the inner binder. -/
def nested : Global 3 Bool 0 :=
  .mu (.branch () (.message ab true) []
    (.mu (.branch () (.message bc false) [] (.var 1) .nil)) .nil)

def protocol := single (.connect ab true) (single (.connect bc true) nested)
def controls : Family 3 Bool := fun r => (project protocol r).getD .end

theorem compiled : compile protocol = some (endpoints controls) := by
  apply compile_iff.mpr
  decide

def repeatSend : Local 3 Bool 0 := .mu (.branch () (.send 1 true) [] (.var 0) .nil)

theorem restored : project nested 0 = some repeatSend ∧
    BinderPolicy.draft.project nested 0 = some (.mu (.branch () (.send 1 true) [] .end .nil)) := by
  decide

theorem arbitrary_rounds (m : Nat) :
    Run LocalStep (List.replicate m (.send 1 true)) repeatSend repeatSend := by
  induction m with
  | zero => exact .empty
  | succ m ih =>
    rw [List.replicate_succ]
    exact .cons (.unfold (.choose .here)) ih

theorem outer_correspondence (k : Capacity) :
    Forward protocol controls k ∧ Backward protocol controls k :=
  projected_correspondence compiled k

example : (verifiedCompile protocol).isSome := by decide

end Mpst.Connection.Examples.Outer
