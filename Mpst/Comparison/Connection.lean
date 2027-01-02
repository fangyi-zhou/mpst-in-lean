import Mpst.Connection.Core.Semantics

namespace Mpst.Comparison.Connection

open Mpst.Connection
variable {n : Nat} {Label : Type} (N : Cfsm.Network n Label)

abbrev States := fun r => Fin (N r).size

/-- A classical machine cannot initiate or close a link. -/
def classical : System n Label (States N) where
  start r := (N r).start
  ended r x := ∀ e y, ¬ (N r).Step e x y
  step r p x y := match p with
    | .send peer l => ∃ h : r ≠ peer, (N r).Step ⟨.send, ⟨r, peer, h⟩, l⟩ x y
    | .recv peer l => ∃ h : peer ≠ r, (N r).Step ⟨.receive, ⟨peer, r, h⟩, l⟩ x y
    | _ => False

def connected (x : Cfsm.Configuration N) : Session Label (States N) :=
  ⟨x.controls, fun c => some (x.queues c)⟩

variable {N} {x y : Cfsm.Configuration N} {a : Cfsm.Event n Label}

private theorem control_iff :
    (∀ r, ControlRule (classical N) (.data a) r (x.controls r) (y.controls r)) ↔
      Cfsm.ControlStep a x.controls y.controls := by
  constructor
  · intro h
    refine ⟨?_, fun r ne => ?_⟩
    · have act := h a.subject
      rcases a with ⟨dir, c, l⟩
      cases dir <;> simpa [ControlRule, Event.port, classical, Cfsm.Event.subject, c.distinct] using act
    · simpa [ControlRule, Event.port, ne] using h r
  · rintro ⟨act, idle⟩ r
    by_cases same : r = a.subject
    · subst r
      rcases a with ⟨dir, c, l⟩
      cases dir <;> simpa [ControlRule, Event.port, classical, Cfsm.Event.subject, c.distinct] using act
    · simpa [ControlRule, Event.port, same] using idle r same

theorem data_iff :
    Step (classical N) none (.data a) (connected N x) (connected N y) ↔ Cfsm.Step a x y := by
  constructor
  · intro h
    refine ⟨control_iff.mp h.controls, ?_, ?_⟩
    · have q := h.queues a.channel
      rcases a with ⟨dir, c, l⟩
      cases dir <;> simpa [QueueRule, connected, Room] using q
    · intro d ne
      rcases a with ⟨dir, c, l⟩
      change d ≠ c at ne
      cases dir <;> simpa [QueueRule, connected, ne] using h.queues d
  · rintro ⟨ctrl, queue, frame⟩
    refine ⟨control_iff.mpr ctrl, ?_⟩
    intro d
    by_cases same : d = a.channel
    · subst d
      rcases a with ⟨dir, c, l⟩
      cases dir <;> simpa [QueueRule, connected, Room] using queue
    · have eq := frame d same
      rcases a with ⟨dir, c, l⟩
      change d ≠ c at same
      cases dir <;> simp [QueueRule, connected, same, eq]

theorem embed_run {trace} (run : Run Cfsm.Step trace x y) :
    Run (Step (classical N) none) (trace.map Event.data) (connected N x) (connected N y) := by
  induction run with
  | empty => exact .empty
  | cons step _ ih => exact .cons (data_iff.mpr step) ih

private theorem remains_connected {t : Session Label (States N)}
    (step : Step (classical N) none (.data a) (connected N x) t) :
    ∃ y, t = connected N y := by
  refine ⟨⟨t.ctrl, fun d => (t.queue d).getD []⟩, ?_⟩
  have eq : t.queue = fun d => some ((t.queue d).getD []) := by
    funext d
    cases h : t.queue d with
    | some => rfl
    | none =>
      have q := step.queues d
      rcases a with ⟨dir, c, l⟩
      rw [h] at q
      cases dir <;> by_cases same : d = c <;> simp [QueueRule, same, connected] at q
  cases t
  exact congrArg (Session.mk _) eq

theorem reflect_run {trace} {t : Session Label (States N)}
    (run : Run (Step (classical N) none) (trace.map Event.data) (connected N x) t) :
    ∃ y, Run Cfsm.Step trace x y ∧ t = connected N y := by
  induction trace generalizing x with
  | nil => cases run; exact ⟨_, .empty, rfl⟩
  | cons a as ih =>
    cases run with
    | cons step tail =>
      obtain ⟨_, rfl⟩ := remains_connected step
      obtain ⟨_, rest, eq⟩ := ih tail
      exact ⟨_, .cons (data_iff.mp step) rest, eq⟩

end Mpst.Comparison.Connection
