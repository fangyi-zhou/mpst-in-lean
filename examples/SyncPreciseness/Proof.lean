import Mpst.Process.Sync.Failure

namespace Mpst.Examples.SyncPreciseness

open Mpst.Scoped Mpst.Process

private abbrev Endpoint := Scoped.Local (Fin 3) String Unit 0
private abbrev Value (_ : Unit) := Unit

-- The first interaction agrees, but the receiver in the next round expects Left.
private def expected : Endpoint :=
  .mu (.branch (.send, 1) "Go" [] (.branch (.receive, 2) "Left" [] (.var 0) .nil) .nil)

private def candidate : Endpoint :=
  .mu (.branch (.send, 1) "Go" [] (.branch (.receive, 2) "Right" [] (.var 0) .nil) .nil)

private def waitsLeft : Endpoint := .branch (.receive, 2) "Left" [] expected .nil
private def waitsRight : Endpoint := .branch (.receive, 2) "Right" [] candidate .nil

private theorem refutes : Scoped.Local.SyncRefutes Scoped.Local.observes Scoped.Local.observes candidate expected := by
  have candidateHead : Scoped.Local.observes candidate (.choice .send 1 ⟨"Go", [], waitsRight⟩ []) :=
    ⟨_, .unfold .branch, rfl⟩
  have expectedHead : Scoped.Local.observes expected (.choice .send 1 ⟨"Go", [], waitsLeft⟩ []) :=
    ⟨_, .unfold .branch, rfl⟩
  refine .send candidateHead expectedHead _ List.mem_cons_self ?_
  intro alternative present _ _
  obtain rfl := List.mem_singleton.mp present
  have candidateWait : Scoped.Local.observes waitsRight (.choice .receive 2 ⟨"Right", [], candidate⟩ []) :=
    ⟨_, .branch, rfl⟩
  have expectedWait : Scoped.Local.observes waitsLeft (.choice .receive 2 ⟨"Left", [], expected⟩ []) :=
    ⟨_, .branch, rfl⟩
  refine .receive candidateWait expectedWait _ List.mem_cons_self ?_
  intro alternative present label _
  obtain rfl := List.mem_singleton.mp present
  exact False.elim ((by decide : ("Left" : String) ≠ "Right") label)

example : ∃ (context : Sync.Context 3 String Value) (program : Proc (Fin 3) String Value 0),
    context.hole = 0 ∧ context.Accepts expected ∧ Typed program candidate ∧
      Sync.CanGetStuck (context.plug program) := by
  have peers : Global.peersDistinct (0 : Fin 3) expected :=
    ⟨by decide, ⟨by decide, trivial, trivial⟩, trivial⟩
  obtain ⟨_, encoded⟩ := Global.characteristic_defined 0 peers
  exact Sync.exists_stuck_replacement_of_refutation (fun _ => ()) encoded (by decide) (by decide) refutes

end Mpst.Examples.SyncPreciseness
