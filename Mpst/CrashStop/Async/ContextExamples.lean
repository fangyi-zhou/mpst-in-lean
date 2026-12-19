import Mpst.CrashStop.Async.Pipeline
import Mpst.CrashStop.Async.CommittedExamples

namespace Mpst.CrashStop.Async.Protocol.Committed

section
open Pending

theorem buffered_forward : Forward trusted up pong pending := by
  apply Pipeline.forward
  apply Pipeline.pending rfl (by intro _ pos; cases pos) rfl
  intro _ _ _ pos
  cases pos
  apply Pipeline.ready
  intro r _ ne
  change r ≠ 1 at ne
  have eq : r = 0 := by omega
  subst r
  rfl

private def outBody : Scoped.Local (Fin 2) (Option Bool) Unit 1 :=
  .branch (.send, 1) (some false) [] (.var 0) .nil

theorem loop_forward : Forward trusted up ping loop := by
  apply Forward.unfold (by intro _ eq; cases eq)
  · constructor
    · intro r _ a eq
      have cases2 : r = 0 ∨ r = 1 := by omega
      rcases cases2 with rfl | rfl
      · change some (.mu outBody : L) = some a at eq
        cases eq
        exact ⟨_, rfl, .inr (implements_unfold (body := outBody) rfl rfl)⟩
      · change some (.mu inputLoopBody : L) = some a at eq
        cases eq
        exact ⟨_, rfl, .inr (implements_unfold (body := inputLoopBody) rfl rfl)⟩
    · intro q empty
      exact .ready (empty _) (.cons (.loop empty) (.cons (.done empty) .nil))
  · apply Pipeline.forward
    apply Pipeline.ready
    intro r _ ne
    change r ≠ 1 at ne
    have eq : r = 0 := by omega
    subst r
    rfl

open Scoped.Local in
private theorem wrap {a b : L} (sub : SyncSubtype a b) :
    SyncSubtype (input a) (input b) := by
  rw [SyncSubtype, SyncSub.eq_1]
  refine ⟨_, _, ⟨_, .branch, rfl⟩, ⟨_, .branch, rfl⟩, .receive ?_⟩
  intro alt present
  rcases List.mem_cons.mp present with rfl | later
  · exact ⟨_, List.mem_cons_self, rfl, rfl, sub⟩
  · rcases List.mem_cons.mp later with rfl | impossible
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, ?_⟩
      change SyncSubtype (.end : L) .end
      rw [SyncSubtype, SyncSub.eq_1]
      exact ⟨_, _, ⟨_, .end, rfl⟩, ⟨_, .end, rfl⟩, .end⟩
    · cases impossible

/-- Exactly n copies of Ping await delivery, with an open loop at the tail. -/
def backlog : Nat → G
  | 0 => loop
  | n+1 => .branch (.pending ab 0) (some false) [] (backlog n) (.cons none [] .end .nil)

private def pendingInput : Nat → L
  | 0 => .mu inputLoopBody
  | n+1 => input (pendingInput n)

private theorem input_le (n : Nat) :
    Scoped.Local.SyncSubtype (pendingInput n) (pendingInput (n+1)) := by
  induction n with
  | zero => exact implements_unfold (body := inputLoopBody) rfl rfl
  | succ _ ih => exact wrap ih

private theorem receiver_focus (n : Nat) : focus ab.receiver (backlog n) = some (backlog n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [backlog, focus, ↓reduceIte, ih]; rfl

private theorem projected (n : Nat) :
    ∃ v, view ab.receiver (backlog n) = some v ∧
      Scoped.Global.projectRecursive ab.receiver v = some (pendingInput n) ∧
      (pendingInput n).distinctLabels := by
  induction n with
  | zero =>
    exact ⟨.mu (.branch ab (some false) [] (.var 0) (.cons none [] .end .nil)), rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, seen, run, valid⟩ := ih
    refine ⟨.branch ab (some false) [] v (.cons none [] .end .nil), ?_, ?_, ?_⟩
    · simp only [backlog, view, ab.distinct.symm, ↓reduceIte, seen]; rfl
    · exact Scoped.Global.projectRecursive_input_pair (c := ab) (by decide) run rfl
    · change (_ && (pendingInput n).distinctLabels && _) = true
      rw [valid]
      rfl

private theorem receiver_result (n : Nat) :
    Plain ab.receiver (backlog n) ∧ project ab.receiver (backlog n) = some (pendingInput n) := by
  obtain ⟨v, seen, run, valid⟩ := projected n
  have eq : visible ab.receiver (backlog n) = some v := by
    simp [visible, receiver_focus, seen]
  exact ⟨by simp [Plain, eq, run], by simpa [valid] using plain_eq eq run⟩

private theorem ping_unique {n : Nat} {h : G}
    (move : Move .selectedOnly trusted up ping (backlog n) h) : h = backlog (n+1) := by
  induction n generalizing h with
  | zero =>
    change Move _ _ _ _ loop _ at move
    unfold loop at move
    generalize eq : ping = e at move
    cases move with
    | crash => cases eq
    | unfold act =>
      change Move _ _ _ _ (.branch (.ready ab) (some false) [] loop (.cons none [] .end .nil)) _ at act
      cases act with
      | send _ pos =>
        cases pos with
        | here => rfl
        | there later => cases later with | there bad => cases bad
      | loss bad => cases bad
      | crash => cases eq
      | ready ne => subst e; exact (ne rfl).elim
  | succ n ih =>
    rw [backlog] at move
    generalize eq : ping = e at move
    cases move with
    | recv | detect | crash => cases eq
    | pending _ bad => cases bad
    | selected _ _ one =>
      cases one with
      | here act =>
        subst e
        rw [ih act]
        rfl

theorem backlog_forward (n : Nat) : Forward trusted up ping (backlog n) := by
  induction n with
  | zero => exact loop_forward
  | succ n ih =>
    rw [backlog]
    apply pending_forward (by intro _ eq; cases eq) (by intro _ pos; cases pos) (receiver_result (n+1)).1
    · intro _ q move
      cases move with
      | action _ _ act =>
        rw [ping_unique (n := n+1) act]
        intro a old
        change project ab.receiver (backlog (n+1)) = some a at old
        rw [(receiver_result (n+1)).2] at old
        cases old
        exact ⟨_, (receiver_result (n+2)).2, .inr (input_le (n+1))⟩
    · intro _ _ _ _ pos
      cases pos
      exact ih

def initialLoop : Config 2 Bool Unit :=
  ⟨fun r => some (if r = 0 then .mu outBody else .mu inputLoopBody), fun _ => some []⟩

/-- Both systems can build every finite backlog without a receive.
    The local receiver remains folded throughout. -/
theorem backlog_reachable (n : Nat) :
    ∃ s, Run (transition trusted) (List.replicate n ping) (up, loop) (up, backlog n) ∧
      Run (Step trusted) (List.replicate n ping) initialLoop s ∧
      Associated up (backlog n) s ∧ s.endpoint = initialLoop.endpoint ∧
      s.queue link = some (List.replicate n (false, [])) := by
  induction n with
  | zero =>
    refine ⟨initialLoop, .empty, .empty, Exact.associated ?_, rfl, rfl⟩
    constructor
    · intro r; simp [initialLoop, up]
    · intro r _
      have cases2 : r = 0 ∨ r = 1 := by omega
      rcases cases2 with rfl | rfl <;> rfl
    · intro d; simp [initialLoop]
    · exact .loop (fun _ _ => rfl)
  | succ n ih =>
    obtain ⟨s, globalRun, localRun, ok, endpoints, fifo⟩ := ih
    let t := (s.advance 0 (.mu outBody)).write link ((s.queue link).map (· ++ [(false, [])]))
    have send : Step trusted ping s t :=
      .send (show s.endpoint link.sender = some (.mu outBody) by rw [endpoints]; rfl)
        (.unfold .selectHead)
    obtain ⟨h, move, final⟩ := backlog_forward n ok send
    have eq : h = backlog (n+1) := by
      cases move with | action _ _ act => exact ping_unique act
    subst h
    rw [List.replicate_succ', List.replicate_succ' (a := (false, []))]
    refine ⟨t, globalRun.append (.cons (middle := (up, backlog (n+1))) ⟨move, rfl⟩ .empty),
      localRun.append (.cons send .empty), final, ?_, ?_⟩
    · funext r
      by_cases eq : r = 0
      · subst r; rfl
      · simp [t, Config.write, Config.advance, replaceAt, eq, endpoints]
    · simp [t, Config.write, replaceAt, fifo]

def getPing : Action 2 Bool Unit := .recv link (false, [])

/-- Any associated implementation, including a subtype with a wider input
    menu, can drain the backlog and return to the recursive protocol. -/
theorem backlog_drain (n : Nat) {s} (ok : Associated up (backlog n) s) :
    ∃ t, Run (transition trusted) (List.replicate n getPing) (up, backlog n) (up, loop) ∧
      Run (Step trusted) (List.replicate n getPing) s t ∧ Associated up loop t := by
  induction n generalizing s with
  | zero => exact ⟨s, .empty, .empty, ok⟩
  | succ n ih =>
    have success : (project ab.receiver (backlog (n+1))).isSome := by
      rw [(receiver_result _).2]; rfl
    rw [backlog] at ok
    obtain ⟨u, matched⟩ := delivery trusted ok .here
      (input_of_plain .here (receiver_result (n+1)).1 success)
    obtain ⟨t, globals, locals, final⟩ := ih matched.residual
    rw [List.replicate_succ]
    exact ⟨t, .cons (middle := (up, backlog n)) ⟨matched.globalStep, rfl⟩ globals,
      .cons matched.localStep locals, final⟩

end

open Independent in
theorem independent_forward : Forward reliable f event before := by
  apply pending_forward (by intro _ eq; cases eq) (by intro _ pos; cases pos) rfl
  · intro _ q move
    cases move with
    | action _ _ act =>
      rw [unique act]
      exact .of_eq rfl
  · intro _ _ _ _ pos
    cases pos
    apply Pipeline.forward
    apply Pipeline.ready
    intro r _ ne
    change r ≠ 3 at ne
    have cases4 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases4 with rfl | rfl | rfl <;> rfl

end Mpst.CrashStop.Async.Protocol.Committed
