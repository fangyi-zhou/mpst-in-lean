import Mpst.Connection.Correspondence.Safety

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type} {S : Fin n → Type}

variable {M : System n Label S} {k : Capacity} {s t : Session Label S}
  {e : Event n Label} {trace : List (Event n Label)}

theorem Step.widen {j : Capacity} (step : Step M k e s t)
    (room : ∀ xs : List Label, Room k xs → Room j xs) : Step M j e s t := by
  refine ⟨step.controls, ?_⟩
  intro d
  have q := step.queues d
  match e with
  | .connect .. | .disconnect .. | .data ⟨.receive, _, _⟩ => exact q
  | .data ⟨.send, c, l⟩ =>
    by_cases eq : d = c
    · subst d
      obtain ⟨xs, before, free, after⟩ := step.send.2
      simp [QueueRule, before, after, room xs free]
    · simpa [QueueRule, eq] using q

theorem Step.unbounded (step : Step M k e s t) : Step M none e s t :=
  step.widen (by simp [Room])

theorem widen_run {j : Capacity} (path : Run (Step M k) trace s t)
    (room : ∀ xs : List Label, Room k xs → Room j xs) : Run (Step M j) trace s t := by
  induction path with
  | empty => exact .empty
  | cons step _ ih => exact .cons (step.widen room) ih

theorem unbound_run (path : Run (Step M k) trace s t) : Run (Step M none) trace s t :=
  widen_run path (by simp [Room])

theorem ProgressAt.unbounded (h : ProgressAt M k s) : ProgressAt M none s where
  role r active := by
    obtain ⟨_, _, _, ⟨_, run⟩, who, step⟩ := h.role r active
    exact ⟨_, _, _, ⟨_, unbound_run run⟩, who, step.unbounded⟩
  connect c l offer := by
    obtain ⟨_, ⟨_, run, idle⟩, ready⟩ := h.connect c l offer
    exact ⟨_, ⟨_, unbound_run run, idle⟩, ready⟩
  drain c := by
    obtain ⟨_, ⟨_, run, idle⟩, empty⟩ := h.drain c
    exact ⟨_, ⟨_, unbound_run run, idle⟩, empty⟩

/-- Check only bounded reachable states. A full queue is permitted if
    no send is offered on that connected pair. -/
def NoOverflow (M : System n Label S) (k : Capacity) :=
  ∀ ⦃s⦄, Reach M k (initial M) s → ∀ (c : Channel n) l xs,
    Offers M s c.sender (.send c.receiver l) → s.queue (reverse c) ≠ none →
    s.queue c = some xs → Room k xs

theorem NoOverflow.restrict (bound : NoOverflow M k) (reach : Reach M k (initial M) s)
    (step : Step M none e s t) : Step M k e s t := by
  refine ⟨step.controls, ?_⟩
  intro d
  have q := step.queues d
  match e with
  | .connect .. | .disconnect .. | .data ⟨.receive, _, _⟩ => exact q
  | .data ⟨.send, c, l⟩ =>
    by_cases eq : d = c
    · subst d
      obtain ⟨back, xs, before, _, after⟩ := step.send
      have offer : Offers M s c.sender (.send c.receiver l) :=
        ⟨_, by simpa [ControlRule, Event.port, Cfsm.Event.subject] using step.controls c.sender⟩
      simp [QueueRule, before, after, bound reach c l xs offer back before]
    · simpa [QueueRule, eq] using q

theorem NoOverflow.replay (bound : NoOverflow M k) (reach : Reach M k (initial M) s)
    (path : Run (Step M none) trace s t) : Run (Step M k) trace s t := by
  induction path with
  | empty => exact .empty
  | cons step _ ih =>
    have first := bound.restrict reach step
    obtain ⟨_, prefixRun⟩ := reach
    exact .cons first (ih ⟨_, prefixRun.append (.cons first .empty)⟩)

theorem NoOverflow.reachable (bound : NoOverflow M k) (path : Reach M none (initial M) t) :
    Reach M k (initial M) t := by
  obtain ⟨_, run⟩ := path
  exact ⟨_, bound.replay ⟨_, .empty⟩ run⟩

/-- A sufficient capacity certificate for arbitrary endpoint systems.
    This makes no assumption of projection or global well-formedness. -/
theorem NoOverflow.lift (bound : NoOverflow M k) (safe : Safe M k) (progress : Progress M k) :
    Safe M none ∧ Progress M none := by
  refine ⟨?_, fun _ path => (progress (bound.reachable path)).unbounded⟩
  intro s path err
  apply safe (bound.reachable path)
  exact err.imp_right fun ⟨stuck, active⟩ => ⟨fun e t step => stuck e t step.unbounded, active⟩

end Mpst.Connection
