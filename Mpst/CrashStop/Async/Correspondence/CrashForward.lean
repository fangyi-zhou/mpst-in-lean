import Mpst.CrashStop.Async.Removal.RemovalQueues
import Mpst.CrashStop.Async.Correspondence.ActorForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {s t : Config n Label SortName}
  {e : Action n Label SortName} {r : Fin n}
  [DecidableEq Label] [DecidableEq SortName]

/-- Global obligations for a failure. They only apply to an unreliable,
    live participant whose projected endpoint has not finished. -/
def CrashReady (R : Fin n → Prop) (f : Failed n) (g : Runtime n Label SortName 0) :=
  ∀ r, ¬ R r → f r = false → ∀ a, project r g = some a → ¬ Scoped.Local.Exposes a .end →
    Active r g ∧ ∃ h, remove f r g = some h ∧
      ∀ i, f i = false → i ≠ r → Retains i g h

theorem crash_forward (tags : Tagged g) (ready : CrashReady R f g)
    (ok : Associated f g s) (step : Step R (.crash r) s t) :
    ∃ h, Reduces R f (.crash r) g h ∧ Associated (mark f r) h t := by
  cases step with
  | crash unreliable on running =>
    have live : f r = false := by
      cases status : f r with
      | true => rw [(ok.stopped _).mpr status] at on; cases on
      | false => rfl
    obtain ⟨a, b, eq, pr, sub⟩ := ok.implements live
    cases Option.some.inj (eq.symm.trans on)
    obtain ⟨active, h, removed, keep⟩ := ready r unreliable live b pr
      (fun ended => running (sub.ended ended))
    have failed := Step.crash unreliable on running
    refine ⟨h, .failure unreliable live active removed,
      associate ?_ (failed.available ok.available) (remove_queues ok.queues tags removed) ?_⟩
    · intro i
      by_cases same : i = r <;> simp [Config.fail, replaceAt, mark, same, ok.stopped]
    · intro i alive
      simp [mark, replaceAt] at alive
      obtain ⟨u, v, actual, projected, rel⟩ :=
        (ok.implements alive.2).retain (keep i alive.2 alive.1)
      exact ⟨u, v, by simp [Config.fail, replaceAt, alive.1, actual], projected, rel⟩

/-- The ordinary-action proof and the failure obligations use different
    state updates. The combined statement tracks both in the global LTS. -/
structure ForwardAt (R : Fin n → Prop) (f : Failed n) (g : Runtime n Label SortName 0) : Prop where
  tags : Tagged g
  failures : CrashReady R f g
  ordinary : ∀ e, Ordinary e → Forward R f e g

theorem ForwardAt.step (cert : ForwardAt R f g) (ok : Associated f g s) (step : Step R e s t) :
    ∃ h, transition R e (f, g) (after f e, h) ∧ Associated (after f e) h t := by
  by_cases ordinary : Ordinary e
  · obtain ⟨h, move, next⟩ := cert.ordinary e ordinary ok step
    refine ⟨h, ⟨move, rfl⟩, ?_⟩
    cases e with
    | crash => exact (ordinary _ rfl).elim
    | _ => exact next
  · unfold Ordinary at ordinary
    obtain ⟨r, ne⟩ := Classical.not_forall.mp ordinary
    have eq := Classical.byContradiction ne
    subst e
    obtain ⟨_, move, next⟩ := crash_forward cert.tags cert.failures ok step
    exact ⟨_, ⟨move, rfl⟩, next⟩

theorem forward_run {trace : List (Action n Label SortName)}
    (cert : ∀ past f' h, Run (transition R) past (f, g) (f', h) → ForwardAt R f' h)
    (ok : Associated f g s) (run : Run (Step R) trace s t) :
    ∃ f' h, Run (transition R) trace (f, g) (f', h) ∧ Associated f' h t := by
  induction run generalizing f g with
  | empty => exact ⟨_, _, .empty, ok⟩
  | @cons e _ _ _ _ step _ ih =>
    obtain ⟨u, move, next⟩ := (cert [] _ _ .empty).step ok step
    obtain ⟨_, _, path, final⟩ := ih (fun past _ _ suffix =>
      cert (e :: past) _ _ (.cons move suffix)) next
    exact ⟨_, _, .cons move path, final⟩

end Mpst.CrashStop.Async.Protocol.Committed
