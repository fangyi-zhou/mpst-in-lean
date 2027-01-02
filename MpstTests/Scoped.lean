import Mpst.Scoped.Fifo.CompiledTraces
import Mpst.Scoped.Projection.Plain
import Mpst.Theory.Cfsm.Correctness

example :
    Mpst.Scoped.Term.rename Fin.succ (.mu (.var 1) : Mpst.Scoped.Term Unit Unit Unit 1) =
      (.mu (.var 2) : Mpst.Scoped.Term Unit Unit Unit 2) := rfl

example :
    Mpst.Scoped.Term.unfold (.var 0 : Mpst.Scoped.Term Unit Unit Unit 1) =
      (.mu (.var 0) : Mpst.Scoped.Term Unit Unit Unit 0) := rfl

private def firstSend : Mpst.Communication (Fin 2) String Unit := ⟨0, 1, by decide, "first", []⟩
private def secondSend : Mpst.Communication (Fin 2) String Unit := ⟨0, 1, by decide, "second", []⟩

open Mpst.Scoped.Async in
example : Traces
    (Mpst.Scoped.Global.message firstSend (Mpst.Scoped.Global.message secondSend .end))
    [⟨.send, firstSend⟩, ⟨.send, secondSend⟩, ⟨.receive, firstSend⟩, ⟨.receive, secondSend⟩] :=
  ⟨.end, .cons .sendHead
    (.cons (.underPendingHead (by decide) .sendHead)
      (.cons .receiveHead (.cons .receiveHead .empty)))⟩

open Mpst.Scoped.Async in
example (after : State (Fin 2) String Unit 0) :
    ¬ Step ⟨.receive, secondSend⟩
      (.branch (.pending (Mpst.Scoped.Global.channel firstSend) 0) "first" []
        (.branch (.pending (Mpst.Scoped.Global.channel secondSend) 0) "second" [] .end .nil) .nil)
      after := by
  intro step
  have different := (receive_pending_head (by rfl) step).2.1
  change "second" = "first" at different
  exact (by decide : "second" ≠ "first") different

private def repeatingGlobal : Mpst.Scoped.Global (Fin 2) String Unit 0 :=
  .mu (Mpst.Scoped.Global.message firstSend (.var 0))

private def repeatingEndpoints (role : Fin 2) : Mpst.Scoped.Local (Fin 2) String Unit 0 :=
  if role = 0 then .mu (.branch (.send, 1) "first" [] (.var 0) .nil)
  else .mu (.branch (.receive, 0) "first" [] (.var 0) .nil)

private theorem twoRoles (role : Fin 2) : role = 0 ∨ role = 1 := by
  have bound := role.isLt
  have values : role.val = 0 ∨ role.val = 1 := by omega
  exact values.imp Fin.ext Fin.ext

private theorem repeatingProject (role : Fin 2) :
    Mpst.Scoped.Global.project role repeatingGlobal = some (repeatingEndpoints role) := by
  rcases twoRoles role with rfl | rfl <;> rfl

private theorem repeatingCompiles (role : Fin 2) :
    ∃ machine, Mpst.Cfsm.compileLocal role (repeatingEndpoints role) = .ok machine := by
  rcases twoRoles role with rfl | rfl <;> exact ⟨_, rfl⟩

private noncomputable def repeatingMachines : Mpst.Cfsm.Network 2 (String × List Unit) :=
  fun role => Classical.choose (repeatingCompiles role)

open Mpst Mpst.Scoped.Async in
example :
    let send := Event.toCfsm ⟨.send, firstSend⟩
    ∃ after, Run Cfsm.Step [send, send] (Cfsm.initial repeatingMachines) after := by
  exact (compiled_traces_iff repeatingProject (fun role => Classical.choose_spec (repeatingCompiles role))
    [⟨.send, firstSend⟩, ⟨.send, firstSend⟩]).mp
      ⟨_, .cons (.unfold .sendHead) (.cons (.underPendingHead (by decide) (.unfold .sendHead)) .empty)⟩
