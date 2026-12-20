import Mpst.CrashStop.Async.MatchContext

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Local (Unambiguous Exposes)
variable {n : Nat} {Label SortName : Type} {r : Fin n}
  {g h : Runtime n Label SortName 0} {R : Fin n → Prop} {f : Failed n}
  {e : Action n Label SortName} {s t : Config n Label SortName}
  {a b u : Local n Label SortName}

theorem attempt_of_step (step : Step R e s t) (ordinary : Ordinary e)
    (on : s.endpoint (subject e) = some a) (sub : Below a b) : Attempt e b := by
  cases step with
  | crash => exact (ordinary _ rfl).elim
  | send live out =>
    cases Option.some.inj (on.symm.trans live)
    obtain ⟨_, sent, _⟩ := sub.send out
    exact ⟨_, sent⟩
  | recv live _ inp | detect _ live _ inp =>
    cases Option.some.inj (on.symm.trans live)
    exact sub.ready inp

theorem Attempt.active (act : Attempt e b) : ¬ Exposes b .end := by
  intro done
  cases e with
  | crash => cases act
  | send =>
    obtain ⟨_, move⟩ := act
    obtain ⟨_, head, pick⟩ := move.exposes
    cases done.unique head
    cases pick
  | recv | detect =>
    obtain ⟨_, _, _, move⟩ := act
    obtain ⟨_, head, pick⟩ := move.exposes
    cases done.unique head
    cases pick

theorem Residual.advance (res : Residual e b u) (unique : Unambiguous b)
    (step : Step R e s t) (on : s.endpoint (subject e) = some a) (sub : Below a b) :
    Unambiguous u ∧ ∃ z, t.endpoint (subject e) = some z ∧ Below z u := by
  cases step with
  | crash => cases res
  | send live out =>
    cases Option.some.inj (on.symm.trans live)
    obtain ⟨_, sent, next⟩ := sub.send out
    cases unique.step_unique sent res
    exact ⟨unique.step sent, _, by simp [subject, Config.write, Config.advance, replaceAt], next⟩
  | recv live _ inp | detect _ live _ inp =>
    cases Option.some.inj (on.symm.trans live)
    obtain ⟨_, accept, next⟩ := sub.matching inp ⟨_, res⟩
    cases unique.step_unique accept res
    exact ⟨unique.step accept, _, by simp [subject, Config.write, Config.advance, replaceAt], next⟩

variable [DecidableEq Label] [DecidableEq SortName]

theorem actor_valid (shape : Shape R f false g) (valid : Valid g) (ord : Ordinary e) :
    ActorForward R f e g := by
  intro s t stopped avail aligned actor step
  obtain ⟨a, b, on, projection, sub⟩ := actor
  have candidate := candidate_of_project projection
  have unique := project_unambiguous projection
  have act := attempt_of_step step ord on sub
  have search := candidate.exposure shape valid act.active
  obtain ⟨h, u, move, queues, res, next⟩ :=
    search.matches shape valid ord stopped avail aligned candidate unique act step
  have after := shape.step (.action ord (subject_live stopped step) move)
  obtain ⟨_, pr, le⟩ := next.project (after.validView (valid.move move) _)
  obtain ⟨det, _, actual, below⟩ := res.advance unique step on sub
  exact ⟨_, move, queues, _, _, actual, pr, widen_projection below det le.sync⟩

theorem ordinary_forward (shape : Shape R f false g) (valid : Valid g) (ord : Ordinary e) :
    Forward R f e g :=
  (actor_valid shape valid ord).forward_valid shape valid ord

end Mpst.CrashStop.Async.Protocol.Committed
