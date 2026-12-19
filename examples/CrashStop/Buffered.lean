/- (*# CrashStop #*) -/
import Mpst.CrashStop.Async

namespace Example.CrashStop.Buffered

open Mpst Mpst.CrashStop.Async Mpst.CrashStop.Async.Stream

def link : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
def back : Cfsm.Channel 2 := ⟨1, 0, by decide⟩
abbrev Msg := Message String Unit
def a : Msg := ("A", [])
def b : Msg := ("B", [])
def finish : Msg := ("Finish", [])
def protocol := initial [a, b, finish]
def blocked := Global.failed [a, b] finish []

def trace : List (Action 2 String Unit) :=
  [.send link a, .send link b, .crash 0, .recv link a, .recv link b, .detect link]

theorem globalRun : Run (Move link) trace protocol .recovered :=
  .cons .send (.cons .send (.cons .crash (.cons .drain (.cons .drain (.cons .detect .empty)))))

theorem projectedRun : Run (Step (reliable link)) trace
    (project link protocol) (project link .recovered) :=
  runs_iff.mpr ⟨_, globalRun, rfl⟩

example : Run (Step (reliable link)) [.crash 0, .detect link]
    (project link protocol) (project link .recovered) :=
  runs_iff.mpr ⟨_, .cons .crash (.cons .detect .empty), rfl⟩

example : (project link blocked).queue back = none := rfl

example {t} : ¬ Step (reliable link) (.detect link) (project link blocked) t :=
  Step.no_early_detection (m := a) (rest := [b]) rfl

-- Detection is still impossible after receiving A.
example {t} : ¬ Step (reliable link) (.detect link)
    (project link (.failed [b] finish [])) t :=
  Step.no_early_detection (m := b) (rest := []) rfl

example : Live (reliable link) (project link protocol) := live

-- Outside the stream projection, let the receiver fail instead.
def beforeLoss := (project link protocol).fail 1

example : Step (fun _ => False) (.crash 1) (project link protocol) beforeLoss :=
  .crash (fun impossible => impossible) (receiver link protocol) (by intro e; cases e)

example : ∃ t, Step (fun _ => False) (.send link a) beforeLoss t ∧ t.queue = beforeLoss.queue := by
  have send : Step (fun _ => False) (.send link a) beforeLoss
      ((beforeLoss.advance 0 (outputs link [b, finish])).write link none) :=
    .send (show beforeLoss.endpoint 0 = some (outputs link [a, b, finish]) from rfl) .selectHead
  exact ⟨_, send, send.loss rfl⟩

end Example.CrashStop.Buffered
