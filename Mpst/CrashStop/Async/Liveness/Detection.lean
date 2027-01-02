import Mpst.CrashStop.Async.Journal.Bridge
import Mpst.CrashStop.Async.Process.Session

namespace Mpst.CrashStop.Async

variable {n : Nat} {L S : Type} {s t x y : Config n L S} {R : Fin n → Prop}

/-- On safe configurations an extra handler cannot enable a new
    detection. The reverse implication needs no safety assumption. -/
theorem Refines.detect_iff (sub : Refines s x) (safe : Safe R x) (c : Cfsm.Channel n) :
    Enabled R s (.detect c) ↔ Enabled R x (.detect c) := by
  constructor
  · rintro ⟨_,move⟩
    obtain ⟨_,matchStep,_⟩ := sub.simulate safe move
    exact ⟨_,matchStep⟩
  · rintro ⟨_,move⟩
    cases move with
    | detect dead on empty read =>
      obtain ⟨_,live,rel⟩ := sub.actual on
      obtain ⟨_,accept,_⟩ := rel.input read
      exact ⟨_,.detect (sub.stopped dead) live (by rw [sub.queues]; exact empty) accept⟩

/-- After any implementation prefix, including crashes, there is a
    matching reference prefix with exactly the same enabled detections. -/
theorem Refines.detections_after (sub : Refines s x) (safe : Safe R x)
    {trace} (run : Run (Step R) trace s t) :
    ∃ y, Run (Step R) trace x y ∧ Refines t y ∧
      ∀ c, Enabled R t (.detect c) ↔ Enabled R y (.detect c) := by
  obtain ⟨_,path,next⟩ := sub.runs safe run
  exact ⟨_,path,next,next.detect_iff (safe_property.after_run safe path)⟩

namespace Journal

/-- The paper's input restriction on live endpoints. Option.Rel also
    requires stopped endpoints to agree. -/
structure Implements (s x : Config n L S) : Prop where
  roles : ∀ i, Option.Rel (fun a b => WellFormed a ∧ Sub a b) (s.endpoint i) (x.endpoint i)
  queues : s.queue = x.queue

theorem Implements.refines (ok : Implements s x) : Refines s x := by
  refine ⟨?_,ok.queues⟩
  intro i
  have rel := ok.roles i
  generalize s.endpoint i = a at *
  generalize x.endpoint i = b at *
  cases rel with
  | none => exact .none
  | some h => exact .some (h.2.below h.1)

end Journal

namespace Protocol.Committed

variable [DecidableEq L] [DecidableEq S] {reliable : Fin n → Bool} {source : Global n L S 0}

/-- Initial association uses structural refinement, including implementations
    which add handlers. This gives all four session theorems. -/
theorem Checked.implementation {V : S → Type} {net : Network n L V}
    (ok : Checked reliable source) (sub : Refines s (initialConfig reliable source))
    (typed : net.Typed s) :
    Session (fun i => reliable i) (fun _ => false) (Scoped.Async.initial source) net :=
  ⟨initial_shape ok.handlers,valid_initial.mpr ⟨ok.guarded,ok.distinct⟩,_,⟨_,ok.exact,sub⟩,typed⟩

theorem Checked.journal_session {V : S → Type} {net : Network n L V}
    (ok : Checked reliable source) (impl : Journal.Implements s (initialConfig reliable source))
    (typed : net.Typed s) :
    Session (fun i => reliable i) (fun _ => false) (Scoped.Async.initial source) net :=
  ok.implementation impl.refines typed

end Protocol.Committed
end Mpst.CrashStop.Async
