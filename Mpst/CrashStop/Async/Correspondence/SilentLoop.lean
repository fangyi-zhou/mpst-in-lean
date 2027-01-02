import Mpst.CrashStop.Async.Core.CommittedStep

namespace Mpst.CrashStop.Async.Protocol.Committed.Silent

def ab : Scoped.Channel (Fin 3) := ⟨0, 1, by decide⟩
def ca : Scoped.Channel (Fin 3) := ⟨2, 0, by decide⟩
def reliable (r : Fin 3) : Prop := r ≠ 0
def up : Failed 3 := fun _ => false
def down := mark up 0

abbrev G := Runtime 3 Bool Unit 0
abbrev S := Config 3 Bool Unit

def loop : Global 3 Bool Unit 0 :=
  .mu (.branch ab (some true) [] (.var 0) (.cons none [] (.var 0) .nil))

/-- C participates before entering the loop. It is not an extra unused role. -/
def source : Global 3 Bool Unit 0 := .branch ca (some false) [] loop .nil
def running := Scoped.Async.initial loop
def failed : G := .mu (.branch (.pending ab 1) (some true) [] (.var 0) (.cons none [] (.var 0) .nil))
def output : Local 3 Bool Unit := .mu (.branch (.send, 1) (some true) [] (.var 0) .nil)
def input : Local 3 Bool Unit :=
  .mu (.branch (.receive, 0) (some true) [] (.var 0) (.cons none [] (.var 0) .nil))

def initial : S := ⟨fun i => some (if i = 0 then .branch (.receive, 2) (some false) [] output .nil
  else if i = 1 then input else .branch (.send, 0) (some false) [] .end .nil), fun _ => some []⟩

def start : S := ⟨fun i => some (if i = 0 then output else if i = 1 then input else .end),
  fun _ => some []⟩

theorem checked (i : Fin 3) : Protocol.project (· != 0) i source = initial.endpoint i := by
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl | rfl | rfl <;> rfl

theorem before : Exact up running start where
  stopped := by intro r; simp [start, up]
  projection := by
    intro r _
    have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases3 with rfl | rfl | rfl <;> rfl
  available := by intro d; simp [start]
  aligned := .loop (fun _ _ => rfl)

def hello : Action 3 Bool Unit := .send (channel ca) (false, [])
def accept : Action 3 Bool Unit := .recv (channel ca) (false, [])

theorem prefix_global : Run (transition reliable) [hello, accept]
    (up, Scoped.Async.initial source) (up, running) := by
  let mid : G := .branch (.pending ca 0) (some false) [] running .nil
  refine .cons (middle := (up, mid)) ⟨.action (by intro r eq; cases eq) rfl (.send rfl .here), rfl⟩
    (.cons (middle := (up, running)) ⟨.action (by intro r eq; cases eq) rfl (.recv .here), rfl⟩ .empty)

theorem prefix_local : Run (Step reliable) [hello, accept] initial start := by
  let mid := (initial.advance 2 .end).write (channel ca) (some [(false, [])])
  have send : Step reliable hello initial mid :=
    .send (show initial.endpoint 2 = some (.branch (.send, 0) (some false) [] .end .nil) from rfl) .selectHead
  have receive : Step reliable accept mid ((mid.advance 0 output).write (channel ca) (some [])) :=
    .recv (show mid.endpoint 0 = some (.branch (.receive, 2) (some false) [] output .nil) from rfl)
      (rest := []) rfl .selectHead
  have eq : (mid.advance 0 output).write (channel ca) (some []) = start := by
    unfold start mid initial Config.write Config.advance
    congr 1
    · funext i
      have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases3 with rfl | rfl | rfl <;> rfl
    · funext d
      simp [replaceAt]
  rw [eq] at receive
  exact .cons send (.cons receive .empty)

theorem crash_global : Reduces reliable up (.crash 0) running failed :=
  .failure (fun ne => ne rfl) rfl ⟨_, rfl, rfl⟩ rfl

theorem crash_local : Step reliable (.crash 0) start (start.fail 0) :=
  .crash (fun ne => ne rfl) (show start.endpoint 0 = some output from rfl)
    (by intro e; cases e with | unfold ex => cases ex)

/-- Reconstruct the pre-repair binder rule at the failing node.
    Simply wrapping the focused body makes C's view unprojectable. -/
def retainBinder (r : Fin 3) : G → Option G
  | .mu body => .mu <$> focus r body
  | g => focus r g

theorem hidden : retainBinder 2 failed = some (.mu (.var 0)) := rfl

theorem no_unrepaired_match : ¬ ∃ h, Reduces reliable up (.crash 0) running h ∧
    ((retainBinder 2 h).bind (projectAt 2)).isSome := by
  rintro ⟨h, move, ok⟩
  have eq : failed = h := Option.some.inj
    ((failure_iff.mp crash_global).2.2.2.symm.trans (failure_iff.mp move).2.2.2)
  subst h
  cases ok

theorem silent : focus 2 failed = some .end := rfl

theorem after_crash : Exact down failed (start.fail 0) where
  stopped := by intro r; simp [Config.fail, replaceAt, start, down, mark, up]
  projection := by
    intro r live
    have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · cases live
    · rfl
    · rfl
  available := crash_local.available before.available
  aligned := .loop (by
    intro c live
    simp [Config.fail, start, down, mark, replaceAt, up] at *
    exact live)

/-- Detection is observable for B and returns both systems to the same pair. -/
theorem detect_loop :
    Reduces reliable down (.detect (channel ab)) failed failed ∧
    Step reliable (.detect (channel ab)) (start.fail 0) (start.fail 0) := by
  refine ⟨.action (by intro r eq; cases eq) rfl (.unfold (.detect rfl (.there .here))), ?_⟩
  have step : Step reliable (.detect (channel ab)) (start.fail 0) ((start.fail 0).advance 1 input) :=
    .detect rfl (show (start.fail 0).endpoint 1 = some input from rfl) rfl
      (.unfold (.selectTail .here))
  have same : (start.fail 0).advance 1 input = start.fail 0 := by
    unfold Config.advance
    congr 1
    funext r
    by_cases eq : r = 1
    · subst r; rfl
    · simp [replaceAt, eq, Config.fail]
  rwa [same] at step

end Mpst.CrashStop.Async.Protocol.Committed.Silent
