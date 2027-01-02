import Mpst.Scoped.Fifo.CompiledTraces

namespace FullMerge.OutputPruning

open Mpst Mpst.Scoped Mpst.Scoped.Async

-- A, B, C and D are numbered 0, 1, 2 and 3.
private def leftChoice : Communication (Fin 4) String Unit := ⟨0, 1, by decide, "left", []⟩
private def sendY : Communication (Fin 4) String Unit := ⟨2, 3, by decide, "y", []⟩
private def toA : Communication (Fin 4) String Unit := ⟨2, 0, by decide, "done", []⟩
private def toB : Communication (Fin 4) String Unit := ⟨2, 1, by decide, "done", []⟩

private abbrev GlobalType := Scoped.Global (Fin 4) String Unit 0

private def k₁ : GlobalType := Scoped.Global.message toA (Scoped.Global.message toB .end)
private def k₂ : GlobalType := Scoped.Global.message toB (Scoped.Global.message toA .end)

private def offer (afterY : GlobalType) : GlobalType :=
  .branch (Scoped.Global.channel sendY) "x" [] k₁ (.cons "y" [] afterY .nil)

private def protocol : GlobalType :=
  .branch (Scoped.Global.channel leftChoice) "left" [] (offer k₁) (.cons "right" [] (offer k₂) .nil)

private def earlyY : Async.Event (Fin 4) String Unit := ⟨.send, sendY⟩

/-- C can send y before A chooses because both continuations offer y. -/
theorem early_y_is_global : Traces protocol [earlyY] :=
  ⟨_, .cons (.underReady (by decide) (by decide) (.sendTail .here) (.cons (.sendTail .here) .nil)) .empty⟩

/-- Pruning y loses a legal finite prefix, regardless of the other endpoints
or the behavior after x. -/
theorem pruning_loses_prefix {endpoints : Endpoints 4 String Unit} {afterX : Endpoint 4 String Unit}
    (pruned : endpoints 2 = .branch (.send, 3) "x" [] afterX .nil) :
    Traces protocol [earlyY] ∧ ¬ Configuration.traces (Configuration.initial endpoints) [earlyY.toCfsm] := by
  refine ⟨early_y_is_global, ?_⟩
  rintro ⟨_, run⟩
  cases run with
  | cons move _ =>
    have action : Local.Step .send 3 "y" [] (endpoints 2) _ := move.1
    rw [pruned] at action
    obtain ⟨head, shown, picked⟩ := Local.observes_step_iff.mpr action
    have expected : Local.observes (.branch (.send, 3) "x" [] afterX .nil)
        (.choice .send 3 ⟨"x", [], afterX⟩ []) := ⟨_, .branch, rfl⟩
    obtain rfl := Local.observes_functional shown expected
    cases picked with
    | choose present =>
      have sameLabel := congrArg Local.Alternative.label (List.mem_singleton.mp present)
      exact (by decide : ("y" : String) ≠ "x") sameLabel

end FullMerge.OutputPruning
