import Mpst.CrashStop.Async.Core.Subtyping
import Mpst.CrashStop.Async.Safety.Fidelity

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t x y : Config n Label SortName} {c : Cfsm.Channel n}
  {a b : Local n Label SortName} {r : Fin n}

theorem Below.reflectReady (h : Below a b) (ready : Scoped.Local.Ready b .send r) :
    Scoped.Local.Ready a .send r := by
  induction h with
  | base rel => exact rel.ready.mpr ready
  | unfold _ ih =>
    obtain ⟨_, _, _, move⟩ := ih ready
    cases move with | unfold step => exact ⟨_, _, _, step⟩

theorem Below.reflectEnd (h : Below a b) (done : Scoped.Local.Exposes a .end) :
    Scoped.Local.Exposes b .end := by
  induction h with
  | base rel =>
    rcases rel with rfl | ⟨sub, _⟩
    · exact done
    obtain ⟨_, _, left, right, heads⟩ := sub.heads
    have obs : Scoped.Local.observes _ .end := ⟨_, done, rfl⟩
    obtain rfl := Scoped.Local.observes_functional obs left
    cases heads
    obtain ⟨head, exposed, shape⟩ := right
    cases head <;> simp [Scoped.Local.headView] at shape
    exact exposed
  | unfold _ ih => exact ih (.unfold done)

namespace Refines

theorem actual (h : Refines s x) (eq : x.endpoint r = some b) :
    ∃ a, s.endpoint r = some a ∧ Below a b := by
  have rel := h.endpoints r
  rw [eq] at rel
  generalize s.endpoint r = v at *
  cases rel with | some sub => exact ⟨_, rfl, sub⟩

theorem stopped (h : Refines s x) (eq : x.endpoint r = none) : s.endpoint r = none := by
  have rel := h.endpoints r
  rw [eq] at rel
  generalize s.endpoint r = v at *
  cases rel; rfl

theorem outputs (h : Refines s x) (valid : DataOutputs x) : DataOutputs s := by
  intro i a r sorts b eq out
  obtain ⟨_, live, sub⟩ := h.live eq
  obtain ⟨_, move, _⟩ := sub.send out
  exact valid live move

/-- Reverse reducibility. Output labels may be narrowed. All other actions match exactly. -/
theorem reflect {e} (h : Refines s x) (valid : DataOutputs x) (can : Enabled R x e) :
    ∃ d, Network.Matches e d ∧ Enabled R s d := by
  obtain ⟨_, step⟩ := can
  cases step with
  | @send _ c _ _ m live out =>
    obtain ⟨_, eq, sub⟩ := h.actual live
    obtain ⟨l, sorts, _, sent⟩ := sub.reflectReady ⟨_, _, _, out⟩
    cases l with
    | none => exact (h.outputs valid eq sent).elim
    | some k => exact ⟨.send c (k, sorts), rfl, _, .send eq sent⟩
  | @recv _ c _ _ _ m live head inp =>
    obtain ⟨_, eq, sub⟩ := h.actual live
    obtain ⟨_, move, _⟩ := sub.input inp
    exact ⟨.recv c m, rfl, _, .recv eq (by rw [h.queues]; exact head) move⟩
  | @crash _ r _ unrel live active =>
    obtain ⟨_, eq, sub⟩ := h.actual live
    exact ⟨.crash r, rfl, _, .crash unrel eq (fun done => active (sub.reflectEnd done))⟩
  | @detect _ c _ _ dead live empty inp =>
    obtain ⟨_, eq, sub⟩ := h.actual live
    obtain ⟨_, move, _⟩ := sub.input inp
    exact ⟨.detect c, rfl, _, .detect (h.stopped dead) eq (by rw [h.queues]; exact empty) move⟩

theorem reducible_iff (h : Refines s x) (safe : Safe R x) (valid : DataOutputs x) :
    (∃ e, Enabled R s e) ↔ ∃ e, Enabled R x e := by
  constructor
  · rintro ⟨e, _, move⟩
    obtain ⟨_, step, _⟩ := h.simulate safe move
    exact ⟨e, _, step⟩
  · rintro ⟨e, can⟩
    obtain ⟨_, _, enabled⟩ := h.reflect valid can
    exact ⟨_, enabled⟩

end Refines

namespace Protocol

variable [DecidableEq Label] [DecidableEq SortName]
  {f : Failed n} {g : Runtime n Label SortName 0} {rule : PendingRule}

/-- Factor Theorem 12 into progress for exact projections and a forward
    simulation obligation. Neither is implied merely by successful projection. -/
theorem Associated.common (assoc : Associated f g s)
    (progress : ∀ x, Exact f g x → DataOutputs x ∧ ∃ e, Enabled R x e)
    (forward : ∀ {e t}, Step R e s t →
      ∃ u, Move rule R f e g u ∧ Associated (after f e) u t) :
    ∃ e t u, Move rule R f e g u ∧ Step R e s t ∧ Associated (after f e) u t := by
  obtain ⟨_, exactProj, sub⟩ := assoc
  obtain ⟨valid, _, can⟩ := progress _ exactProj
  obtain ⟨_, _, _, step⟩ := sub.reflect valid can
  obtain ⟨_, move, next⟩ := forward step
  exact ⟨_, _, _, move, step, next⟩

end Protocol
end Mpst.CrashStop.Async
