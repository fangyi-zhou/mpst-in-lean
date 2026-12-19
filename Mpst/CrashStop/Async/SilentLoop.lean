import Mpst.CrashStop.Async.SenderMatch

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

theorem hidden : focus 2 failed = some (.mu (.var 0)) := rfl
theorem rejected : project 2 failed = none := rfl

theorem impossible (s : S) : ¬ Associated down failed s := by
  rintro ⟨x, ex, _⟩
  have eq := ex.projection 2 rfl
  rw [rejected] at eq
  cases (ex.stopped 2).mp eq.symm

theorem forward_fails : Associated up running start ∧ Step reliable (.crash 0) start (start.fail 0) ∧
    ¬ ∃ h, Reduces reliable up (.crash 0) running h ∧ Associated down h (start.fail 0) := by
  refine ⟨⟨start, before, ⟨?_, rfl⟩⟩, crash_local, ?_⟩
  · intro r
    exact .some (.base (.inl rfl))
  · rintro ⟨h, move, ok⟩
    have eq : failed = h := Option.some.inj
      ((failure_iff.mp crash_global).2.2.2.symm.trans (failure_iff.mp move).2.2.2)
    subst h
    exact impossible _ ok

end Mpst.CrashStop.Async.Protocol.Committed.Silent
