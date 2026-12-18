import Mpst.Process.SyncProjection

namespace ScribbleChoices

open Mpst Mpst.Process.Sync

/-- Full projection checks the dual of every offered output at a ready
rendezvous, even after an arbitrary synchronous execution. This statement
uses indexed roles and does not assume a source-level decision event. -/
theorem offers_accepted {n : Nat} {global : Scoped.Global (Fin n) String String 0}
    {types after : Scoped.Async.Endpoints n String String}
    (projected : ∀ role, Scoped.Global.projectFull role global = some (types role))
    {trace} (run : Run typeStep trace types after) :
    OutputCompatible after :=
  (typeSafe_of_projectFull projected trace after run).1

/-- Test2 after lowering, with C numbered 0 and S numbered 1. -/
private def test2Global : Scoped.Global (Fin 2) String String 0 :=
  let cs : Scoped.Channel (Fin 2) := ⟨0, 1, by decide⟩
  .mu (.branch cs "m" [] (.mu (.branch cs "m" [] (.var 0)
    (.cons "fin" [] .end .nil))) .nil)

private def test2Endpoints : Scoped.Async.Endpoints 2 String String :=
  fun role => (Scoped.Global.projectFull role test2Global).getD .end

example {after trace} (run : Run typeStep trace test2Endpoints after) : OutputCompatible after := by
  apply offers_accepted (global := test2Global) _ run
  intro role
  have bound := role.isLt
  have cases : role = 0 ∨ role = 1 := by omega
  have ok : (Scoped.Global.projectFull role test2Global).isSome := by
    rcases cases with rfl | rfl <;> native_decide
  unfold test2Endpoints
  cases h : Scoped.Global.projectFull role test2Global with
  | some => rfl
  | none => rw [h] at ok; cases ok

end ScribbleChoices
