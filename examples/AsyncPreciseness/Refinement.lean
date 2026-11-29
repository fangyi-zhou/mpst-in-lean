import Mpst.Scoped.AsyncFailure
import Mpst.Scoped.AsyncPrunedTrace

namespace Mpst.Examples.AsyncPreciseness

open Mpst.Scoped.Local.Async

private abbrev Event := Action (Fin 3) String Unit

private def ping : Event := ⟨.send, 1, "Ping", []⟩
private def pong : Event := ⟨.receive, 1, "Pong", []⟩
private def notice : Event := ⟨.receive, 2, "Notice", []⟩

-- Ping can be sent before receiving Pong, even on the same channel pair.
example : Refines (Path.prepend [ping, pong] .end) (Path.prepend [pong, ping] .end) := by
  apply Refines.of_step
  exact .matchAction ping [pong] (Path.prepend [pong] .end) .end
    (by intro action member; obtain rfl := List.mem_singleton.mp member; exact .inl rfl)
    (fun _ _ _ => Iff.rfl) (Refines.refl _)

private def pongForever : Path Event :=
  ⟨fun _ => some pong, fun _ stopped => by cases stopped⟩

-- Repeating Pong forever cannot forget an initial input from another peer.
example : ¬ Refines pongForever (.cons notice pongForever) := by
  intro related
  have present : (Path.cons notice pongForever).Occurs (fun a => a.direction = .receive ∧ a.peer = 2) :=
    ⟨0, notice, rfl, rfl, rfl⟩
  obtain ⟨_, event, found, _, peer⟩ := (related.sameActions .receive 2).mpr present
  have same : pong = event := Option.some.inj found
  subst event
  exact (by decide : (1 : Fin 3) ≠ 2) peer

private def stop : Event := ⟨.send, 1, "Stop", []⟩

-- Two distinct labels on one outgoing channel cannot change FIFO order.
example : ¬ Refines (Path.prepend [ping, stop] .end) (Path.prepend [stop, ping] .end) := by
  have failed : TerminalFailure (Path.prepend [ping, stop] .end) (Path.prepend [stop, ping] .end) :=
    .barrier ping stop (.cons stop .end) (.cons ping .end) []
      (by simp) (by simp [Action.CanOvertake, ping, stop])
      (fun same => (by decide : ("Stop" : String) ≠ "Ping") (congrArg Action.label same))
  exact (Refutes.blocked failed.no_rule).not_refines

private def loopingSender : Mpst.Scoped.Local (Fin 3) String Unit 0 :=
  .mu (.branch (.send, 1) "Ping" [] (.var 0) (.cons "Stop" [] (.var 0) .nil))

-- A single-output pruning can select different labels on recursive visits.
example : ∃ tree residual, Prunes .send Mpst.Scoped.Local.observes loopingSender tree ∧
    FollowTrace Tree.observes [ping, stop] tree residual := by
  have chosen : Mpst.Run (fun (event : Event) =>
      Mpst.Scoped.Local.Step event.direction event.peer event.label event.sorts)
      [ping, stop] loopingSender loopingSender :=
    .cons (.unfold .selectHead) (.cons (.unfold (.selectTail .here)) .empty)
  exact exists_pruning_of_local_run (by decide) (by decide) chosen

end Mpst.Examples.AsyncPreciseness
