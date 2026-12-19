import Mpst.CrashStop.Async.CrashForward
import Mpst.CrashStop.Async.CorrespondenceExamples

namespace Mpst.CrashStop.Async.Protocol.Committed.Silent

variable {s t : S} {e : Action 3 Bool Unit} {h : G}

theorem crash_ready : CrashReady reliable up running := by
  intro r unreliable _ _ _ _
  have eq : r = 0 := Classical.byContradiction unreliable
  subst r
  refine ⟨(failure_iff.mp crash_global).2.2.1, failed,
    (failure_iff.mp crash_global).2.2.2, ?_⟩
  intro i _ ne
  have two : i = 1 ∨ i = 2 := by omega
  rcases two with rfl | rfl <;> exact Retains.of_eq rfl

theorem refined_crash (ok : Associated up running s) (step : Step reliable (.crash 0) s t) :
    Associated down failed t := by
  obtain ⟨_, move, after⟩ := crash_forward (tagged_initial (reliable := (· != 0)) (a := loop) rfl)
    crash_ready ok step
  have eq := Option.some.inj ((failure_iff.mp crash_global).2.2.2.symm.trans
    (failure_iff.mp move).2.2.2)
  exact eq.symm ▸ after

abbrev signal : Action 3 Bool Unit := .detect (channel ab)

private def opened : G := .branch (.pending ab 1) (some true) [] failed (.cons none [] failed .nil)

private theorem unique_move {e : Action 3 Bool Unit} {g h : G}
    (move : Move .selectedOnly reliable down e g h)
    (root : g = failed ∨ g = opened) (ordinary : Ordinary e) : e = signal ∧ h = failed := by
  induction move using Move.rec
      (motive_2 := fun _ _ _ _ => True)
      (motive_3 := fun e i gs _ _ => ∀ k args, Scoped.Async.At k args failed i gs → Ordinary e → e = signal) with
  | nil | cons => trivial
  | send | loss | ready => rcases root with eq | eq <;> cases eq
  | crash => exact (ordinary _ rfl).elim
  | unfold _ ih =>
    rcases root with eq | eq
    · cases eq; exact ih (.inr rfl) ordinary
    · cases eq
  | pending _ bad => cases bad
  | recv pos =>
    rcases root with eq | eq <;> cases eq
    cases pos with | there sel => cases sel
  | detect _ pos =>
    rcases root with eq | eq <;> cases eq
    cases pos with | there sel => cases sel; exact ⟨rfl, rfl⟩
  | selected ne _ _ ih =>
    rcases root with eq | eq <;> cases eq
    have eq := ih none [] (.there .here) ordinary
    subst_vars
    exact (ne rfl).elim
  | here _ ih =>
    rename_i k args pos ord
    cases pos
    exact (ih (.inl rfl) ord).1
  | there _ ih =>
    rename_i k args pos ord
    cases pos with | there sel => exact ih _ _ sel ord

theorem only_global (step : Reduces reliable down e failed h) : e = signal ∧ h = failed := by
  cases step with
  | action ordinary _ move => exact unique_move move (.inl rfl) ordinary
  | @failure r _ _ unreliable live =>
    have eq : r = 0 := Classical.byContradiction unreliable
    subst r; cases live

private theorem actor_is_receiver (ok : Associated down failed s) (step : Step reliable e s t) :
    Ordinary e ∧ subject e = ab.receiver := by
  have off : s.endpoint 0 = none := (ok.stopped 0).mpr rfl
  have who {i a dir peer k args z} (live : s.endpoint i = some a)
      (act : Scoped.Local.Step dir peer k args a z) : i = ab.receiver := by
    have ne : i ≠ 0 := by intro eq; subst i; rw [off] at live; cases live
    have cases2 : i = 1 ∨ i = 2 := by omega
    rcases cases2 with rfl | rfl
    · rfl
    obtain ⟨_, _, on, pr, sub⟩ := ok.implements (r := 2) rfl
    cases Option.some.inj (on.symm.trans live)
    change some (.end : Local 3 Bool Unit) = _ at pr
    cases pr
    cases dir with
    | send => obtain ⟨_, out, _⟩ := sub.send act; cases out
    | receive => obtain ⟨_, _, _, inp⟩ := sub.ready act; cases inp
  cases step with
  | @crash _ r _ unreliable live _ =>
    have eq : r = 0 := Classical.byContradiction unreliable
    subst r; rw [off] at live; cases live
  | send live act | recv live _ act | detect _ live _ act =>
    exact ⟨(by intro _ eq; cases eq), who live act⟩

theorem match_local (ok : Associated down failed s) (step : Step reliable e s t) :
    e = signal ∧ Associated down failed t := by
  obtain ⟨ordinary, actor⟩ := actor_is_receiver ok step
  obtain ⟨_, _, u, _, move, localStep, next⟩ := failed_progress ok
  obtain ⟨rfl, rfl⟩ := only_global move
  have recv : ∃ a, Receiving s ab none [] a := by
    cases localStep with | detect _ on _ read => exact ⟨_, _, on, read⟩
  obtain ⟨_, input⟩ := recv
  obtain ⟨eq, rfl⟩ := receiver_unique input (fun _ live => ok.deterministic live)
    step actor ordinary localStep rfl (by intro _ eq; cases eq)
  exact ⟨eq, next⟩

theorem match_global (ok : Associated down failed s) (step : Reduces reliable down e failed h) :
    ∃ t, Step reliable e s t ∧ Associated down h t := by
  obtain ⟨rfl, rfl⟩ := only_global step
  obtain ⟨_, _, _, _, move, localStep, next⟩ := failed_progress ok
  obtain ⟨rfl, rfl⟩ := only_global move
  exact ⟨_, localStep, next⟩

theorem stays_associated {trace} (ok : Associated down failed s)
    (run : Run (Step reliable) trace s t) : Associated down failed t := by
  induction run with
  | empty => exact ok
  | cons step _ ih => exact ih (match_local ok step).2

/-- For every associated implementation of the failed loop, finite
    traces coincide and the implementation stays associated after each run. -/
theorem trace_iff (ok : Associated down failed s) (trace : List (Action 3 Bool Unit)) :
    Run (transition reliable) trace (down, failed) (down, failed) ↔
      ∃ t, Run (Step reliable) trace s t := by
  induction trace generalizing s with
  | nil => exact ⟨fun _ => ⟨s, .empty⟩, fun _ => .empty⟩
  | cons e rest ih =>
    constructor
    · intro run
      cases run with
      | @cons _ _ mid _ _ step suffix =>
        obtain ⟨f, h⟩ := mid
        obtain ⟨move, state⟩ := step
        obtain ⟨u, action, next⟩ := match_global ok move
        obtain ⟨rfl, rfl⟩ := only_global move
        change f = down at state
        subst f
        obtain ⟨t, path⟩ := (ih next).mp suffix
        exact ⟨t, .cons action path⟩
    · rintro ⟨_, run⟩
      cases run with
      | cons step suffix =>
        obtain ⟨rfl, next⟩ := match_local ok step
        exact .cons (middle := (down, failed)) ⟨detect_loop.1, rfl⟩
          ((ih next).mpr ⟨_, suffix⟩)

end Mpst.CrashStop.Async.Protocol.Committed.Silent
