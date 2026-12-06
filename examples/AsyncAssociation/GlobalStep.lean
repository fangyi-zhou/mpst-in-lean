import Mpst.Scoped.AsyncAssociationStep

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Async (Event Phase State)
open Scoped.Async.Association

private abbrev Runtime := State (Fin 3) String Unit 0

private def control (label : String) : Communication (Fin 3) String Unit :=
  ⟨0, 1, by decide, label, []⟩

private def data : Communication (Fin 3) String Unit :=
  ⟨0, 2, by decide, "Data", []⟩

private def acknowledgement : Communication (Fin 3) String Unit :=
  ⟨1, 2, by decide, "Ack", []⟩

private def ready (message : Communication (Fin 3) String Unit) (next : Runtime) : Runtime :=
  .branch (.ready (Global.channel message)) message.label message.payloads next .nil

private def pending (message : Communication (Fin 3) String Unit) (next : Runtime) : Runtime :=
  .branch (.pending (Global.channel message) 0) message.label message.payloads next .nil

/-- The receiver of an earlier unsent control may send on another channel. -/
example : Step ⟨.send, acknowledgement⟩
    (ready (control "Left") (ready acknowledgement .end))
    (ready (control "Left") (pending acknowledgement .end)) :=
  .underReady (by decide) (.keep (.send .here) .nil)

/-- The receiver of a pending control may send before consuming that control. -/
example : Step ⟨.send, acknowledgement⟩
    (pending (control "Left") (ready acknowledgement .end))
    (pending (control "Left") (pending acknowledgement .end)) :=
  .underPending (.inl rfl) (.send .here)

/-- An early send may keep either branch when it is available in both. -/
theorem distinct_residuals_for_one_send :
    let source : Runtime :=
      .branch (.ready (Global.channel (control "Left"))) "Left" [] (ready data .end)
        (.cons "Right" [] (ready data .end) .nil)
    ∃ first last, Step ⟨.send, data⟩ source first ∧ Step ⟨.send, data⟩ source last ∧ first ≠ last := by
  refine ⟨ready (control "Left") (pending data .end), ready (control "Right") (pending data .end), ?_, ?_, ?_⟩
  · exact .anticipateSend rfl (by decide) (.keep (.send .here) (.discard .nil))
  · exact .anticipateSend rfl (by decide) (.discard (.keep (.send .here) .nil))
  · intro same
    have labels := congrArg (fun term : Runtime => match term with
      | .branch _ label _ _ _ => label
      | _ => "") same
    exact (by decide : "Left" ≠ "Right") labels

/-- The en-route context may never skip the head of the same FIFO. -/
example (after : Runtime) :
    ¬ Step ⟨.receive, control "Right"⟩
      (pending (control "Left") (pending (control "Right") .end)) after := by
  intro step
  have label := (pending_receive_eq rfl rfl step).1
  exact (by decide : "Right" ≠ "Left") label

end Mpst.Examples.AsyncAssociation
