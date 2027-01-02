import Mpst.CrashStop.Async.Correspondence.OrdinaryForward
import Mpst.CrashStop.Async.Examples.Committed

namespace Mpst.CrashStop.Async.Protocol.Committed

section
open Pending

theorem buffered_forward : Forward trusted up pong pending := by
  apply ordinary_forward _ ⟨rfl, by decide⟩ (by intro _ eq; cases eq)
  simp [pending, second, Shape, MenuShape, PhaseOK, up, Scoped.Branches.labels]

private def outBody : Scoped.Local (Fin 2) (Option Bool) Unit 1 :=
  .branch (.send, 1) (some false) [] (.var 0) .nil

/-- Exactly n copies of Ping await delivery, with an open loop at the tail. -/
def backlog : Nat → G
  | 0 => loop
  | n+1 => .branch (.pending ab 0) (some false) [] (backlog n) (.cons none [] .end .nil)

private theorem backlog_ok (n : Nat) : Shape trusted up false (backlog n) ∧ Valid (backlog n) := by
  induction n with
  | zero =>
    refine ⟨?_, rfl, by decide⟩
    simp [backlog, loop, Shape, MenuShape, PhaseOK, up, Scoped.Branches.labels]
  | succ n ih =>
    rw [backlog]
    exact ⟨⟨⟨rfl, _, rfl, by simp, by simp⟩, by simp, ih.1, by simp [MenuShape, Shape]⟩,
      valid_branch.mpr ⟨by decide, ih.2, ⟨rfl, rfl⟩⟩⟩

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

theorem backlog_forward (n : Nat) : Forward trusted up ping (backlog n) :=
  ordinary_forward (backlog_ok n).1 (backlog_ok n).2 (by intro _ eq; cases eq)

theorem loop_forward : Forward trusted up ping loop := backlog_forward 0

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
    obtain ⟨shape, valid⟩ := backlog_ok (n+1)
    rw [backlog] at ok shape valid
    obtain ⟨_, _, on, pr, below⟩ := ok.implements (r := ab.receiver) rfl
    obtain ⟨_, inputStep, _⟩ := (candidate_of_project pr).input .here
    obtain ⟨_, actual, _⟩ := below.input inputStep
    obtain ⟨_, head, _⟩ := data_queue .here ok.queues
    have read := Step.recv (R := trusted) (s := s) (c := link) (m := (false, [])) on head actual
    obtain ⟨h, move, next⟩ := ordinary_forward shape valid (by intro _ eq; cases eq) ok read
    have same : h = backlog n := by
      cases move with
      | action _ _ act =>
        generalize eq : Action.recv link (false, []) = e at act
        cases act with
        | recv pos => cases pos; rfl
        | detect | crash => cases eq
        | pending _ bad => cases bad
        | selected ne => subst e; exact (ne rfl).elim
    subst h
    obtain ⟨t, globals, locals, final⟩ := ih next
    rw [List.replicate_succ]
    exact ⟨t, .cons (middle := (up, backlog n)) ⟨move, rfl⟩ globals,
      .cons read locals, final⟩

end

open Independent in
theorem independent_forward : Forward reliable f event before := by
  apply ordinary_forward _ ⟨rfl, by decide⟩ (by intro _ eq; cases eq)
  simp [before, other, Shape, MenuShape, PhaseOK, reliable, ab, cd, f, Scoped.Branches.labels]

end Mpst.CrashStop.Async.Protocol.Committed
