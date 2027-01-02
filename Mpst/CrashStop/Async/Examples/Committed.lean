import Mpst.CrashStop.Async.Core.CommittedStep
import Mpst.CrashStop.Async.Core.Independent

namespace Mpst.CrashStop.Async.Protocol.Committed

section Two
open Pending

theorem two_sends :
    Exact up pending middle ∧ Reduces trusted up pong pending both ∧
    Step trusted pong middle sentBoth ∧ Exact up both sentBoth := by
  obtain ⟨before, move, step, final⟩ := matched
  refine ⟨⟨before.stopped, ?_, before.available, before.aligned⟩,
    .action (by intro r eq; cases eq) rfl move, step,
    ⟨final.stopped, ?_, final.available, final.aligned⟩⟩
  all_goals
    intro r _
    have two : r = 0 ∨ r = 1 := by omega
    rcases two with rfl | rfl <;> rfl

/-- Failure after Ping preserves Ping and commits the next interaction to recovery. -/
def recovery : G := .branch (.pending ab 1) (some true) [] .end (.cons none [] .end .nil)
def failed : G := .branch (.pending ab 0) (some false) [] recovery (.cons none [] .end .nil)

theorem sender_failure :
    transition trusted (.crash 0) (up, pending) (mark up 0, failed) ∧
    Step trusted (.crash 0) middle (middle.fail 0) ∧ Exact (mark up 0) failed (middle.fail 0) := by
  have crash : Step trusted (.crash 0) middle (middle.fail 0) :=
    .crash (by simp [trusted]) (show middle.endpoint 0 = some out from rfl) (by intro e; cases e)
  refine ⟨⟨.failure (by simp [trusted]) rfl ⟨_, rfl, rfl⟩ rfl, rfl⟩, crash, ?_⟩
  constructor
  · intro r
    have two : r = 0 ∨ r = 1 := by omega
    rcases two with rfl | rfl <;> decide
  · intro r alive
    have two : r = 0 ∨ r = 1 := by omega
    rcases two with rfl | rfl
    · cases alive
    · rfl
  · exact crash.available exact_middle.available
  · refine .data .here (rest := []) rfl (.detect (.there .here) rfl (.done ?_))
    intro d live
    simp [mark, replaceAt, up] at live
    by_cases eq : d = channel ab <;> simp [replaceAt, Config.fail, middle, link, live, eq]

def received : Config 2 Bool Unit :=
  ((middle.fail 0).advance 1 (.branch (.receive, 0) (some true) [] .end
    (.cons none [] .end .nil))).write link (some [])

theorem drain_first :
    Reduces trusted (mark up 0) (.recv link (false, [])) failed recovery ∧
    Step trusted (.recv link (false, [])) (middle.fail 0) received ∧
    Reduces trusted (mark up 0) (.detect link) recovery .end ∧
    Step trusted (.detect link) received (received.advance 1 .end) := by
  refine ⟨.action (by intro r eq; cases eq) rfl (.recv .here),
    .recv (show (middle.fail 0).endpoint 1 = some inp from rfl) (rest := []) rfl .selectHead,
    .action (by intro r eq; cases eq) rfl (.detect rfl (.there .here)), ?_⟩
  exact .detect rfl (show received.endpoint 1 = some (.branch (.receive, 0)
    (some true) [] .end (.cons none [] .end .nil)) from rfl) rfl (.selectTail .here)

theorem finished_sender {h} : ¬ Reduces trusted up (.crash 0) both h := by
  intro step
  obtain ⟨_, _, ⟨visible, eq, active⟩, _⟩ := failure_iff.mp step
  have same : visible = .end := Option.some.inj
    (eq.symm.trans (show focus 0 both = some .end from rfl))
  subst visible
  cases active

theorem receiver_failure :
    Reduces (fun _ => False) up (.crash 1) pending second ∧
    Reduces (fun _ => False) (mark up 1) pong second .end :=
  ⟨.failure id rfl ⟨_, rfl, rfl⟩ rfl, .action (by intro r eq; cases eq) rfl (.loss rfl .here)⟩

def loop : G := .mu (.branch (.ready ab) (some false) [] (.var 0) (.cons none [] .end .nil))
def one : G := .branch (.pending ab 0) (some false) [] loop (.cons none [] .end .nil)
def two : G := .branch (.pending ab 0) (some false) [] one (.cons none [] .end .nil)

def inputLoopBody : Scoped.Local (Fin 2) (Option Bool) Unit 1 :=
  .branch (.receive, 0) (some false) [] (.var 0) (.cons none [] .end .nil)

def input (tail : L) : L := .branch (.receive, 0) (some false) [] tail (.cons none [] .end .nil)

theorem recursive_sends : Reduces trusted up ping loop one ∧ Reduces trusted up ping one two ∧
    project 0 two = project 0 loop ∧ project 1 loop = some (.mu inputLoopBody) ∧
    project 1 two = some (input (Scoped.Term.unfold inputLoopBody)) := by
  exact ⟨.action (by intro r eq; cases eq) rfl (.unfold (.send rfl .here)),
    .action (by intro r eq; cases eq) rfl
      (.selected (by decide) rfl (.here (.unfold (.send rfl .here)))), rfl, rfl, rfl⟩

theorem recursive_drain :
    Reduces trusted up (.recv link (false, [])) two one ∧
    Reduces trusted up (.recv link (false, [])) one loop ∧
    Scoped.Local.Step .receive ab.sender (some false) [] (input (Scoped.Term.unfold inputLoopBody))
      (Scoped.Term.unfold inputLoopBody) ∧
    Scoped.Local.Step .receive ab.sender (some false) [] (Scoped.Term.unfold inputLoopBody)
      (.mu inputLoopBody) :=
  ⟨.action (by intro r eq; cases eq) rfl (.recv .here),
    .action (by intro r eq; cases eq) rfl (.recv .here), .selectHead, .selectHead⟩

end Two

section Four
open Independent

theorem independent_send : Exact f before initial ∧ Reduces reliable f event before afterSend ∧
    Step reliable event initial localAfter ∧ Exact f afterSend localAfter := by
  obtain ⟨step, _, queues⟩ := committed_match
  refine ⟨⟨associated.stopped, ?_, associated.available, associated.aligned⟩,
    .action (by intro r eq; cases eq) rfl moves, step,
    ⟨?_, ?_, step.available associated.available, queues⟩⟩
  all_goals
    intro r
    have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> first | (intro _; rfl) | decide

/-- If B crashes after both sends, only the A-to-B queue disappears. -/
theorem independent_failure :
    Reduces (fun _ => False) f (.crash 1) afterSend sent ∧
    Step (fun _ => False) (.crash 1) localAfter (localAfter.fail 1) ∧
    Exact (mark f 1) sent (localAfter.fail 1) := by
  have crash : Step (fun _ => False) (.crash 1) localAfter (localAfter.fail 1) :=
    .crash id (show localAfter.endpoint 1 = some (.branch (.receive, 0) (some false) []
      .end (.cons none [] .end .nil)) from rfl) (by intro h; cases h)
  refine ⟨.failure id rfl ⟨_, rfl, rfl⟩ rfl, crash,
    ⟨?_, ?_, crash.available independent_send.2.2.2.available, ?_⟩⟩
  · intro r
    have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> decide
  · intro r active
    have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> first | rfl | cases active
  · refine .data .here (rest := []) rfl (.done ?_)
    intro d alive
    simp [mark, replaceAt, f] at alive
    have diff : d ≠ channel ab := fun eq => alive (eq ▸ rfl)
    by_cases eq : d = channel cd <;>
      simp [Config.fail, localAfter, Config.write, Config.advance, replaceAt, initial, eq, diff, alive]

end Four
end Mpst.CrashStop.Async.Protocol.Committed
