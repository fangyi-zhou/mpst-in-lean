import Mpst.Connection.Core.Syntax

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type} {S : Fin n → Type}

/-- A local transition system for each role, with a distinguished initial control. -/
structure System (n : Nat) (Label : Type) (S : Fin n → Type) where
  start : ∀ r, S r
  step : ∀ r, Port n Label → S r → S r → Prop
  ended : ∀ r, S r → Prop

abbrev Buffer (Label : Type) := Option (List Label)
abbrev Queues (n : Nat) (Label : Type) := Channel n → Buffer Label

structure Session (Label : Type) (S : Fin n → Type) where
  ctrl : ∀ r, S r
  queue : Queues n Label

def initial (M : System n Label S) : Session Label S := ⟨M.start, fun _ => none⟩

/-- No capacity limit is ω. Positive finite values give the paper's k-steps.
    Zero is also defined, disabling all sends. -/
abbrev Capacity := Option Nat

def Room (k : Capacity) (q : List Label) := ∀ b, k = some b → q.length < b

/-- Figure 3 uses receiver-first indices. Here c points from sender to receiver.
    Each clause specifies exactly what can change at channel d. -/
def QueueRule (k : Capacity) (e : Event n Label) (d : Channel n)
    (q q' : Buffer Label) : Prop :=
  match e with
  | .connect c _ =>
    if d = c ∨ d = reverse c then q = none ∧ q' = some [] else q' = q
  | .disconnect c =>
    if d = c then q = some [] ∧ q' = none else q' = q
  | .data ⟨.send, c, l⟩ =>
    if d = c then ∃ xs, q = some xs ∧ Room k xs ∧ q' = some (xs ++ [l])
    else q' = q ∧ (d = reverse c → q ≠ none)
  | .data ⟨.receive, c, l⟩ =>
    if d = c then ∃ xs, q = some (l :: xs) ∧ q' = some xs else q' = q

def ControlRule (M : System n Label S) (e : Event n Label) (r : Fin n) (a b : S r) :=
  match e.port r with
  | none => b = a
  | some p => M.step r p a b

structure Step (M : System n Label S) (k : Capacity) (e : Event n Label)
    (s t : Session Label S) : Prop where
  controls : ∀ r, ControlRule M e r (s.ctrl r) (t.ctrl r)
  queues : ∀ d, QueueRule k e d (s.queue d) (t.queue d)

variable {M : System n Label S} {s t : Session Label S} {e : Event n Label} {k : Capacity}

def Reach (M : System n Label S) (k : Capacity) (s t : Session Label S) :=
  ∃ trace, Run (Step M k) trace s t

theorem Step.idle (step : Step M k e s t) {r} (idle : ¬ e.Subject r) : t.ctrl r = s.ctrl r := by
  have eq : e.port r = none := Classical.byContradiction idle
  simpa [ControlRule, eq] using step.controls r

theorem Step.handshake {c : Channel n} {l : Label} (step : Step M k (.connect c l) s t) :
    M.step c.sender (.request c.receiver l) (s.ctrl c.sender) (t.ctrl c.sender) ∧
    M.step c.receiver (.accept c.sender l) (s.ctrl c.receiver) (t.ctrl c.receiver) ∧
    s.queue c = none ∧ s.queue (reverse c) = none ∧
    t.queue c = some [] ∧ t.queue (reverse c) = some [] := by
  have a := step.queues c
  have b := step.queues (reverse c)
  simp [QueueRule] at a b
  refine ⟨?_, ?_, a.1, b.1, a.2, b.2⟩
  · simpa [ControlRule, Event.port] using step.controls c.sender
  · simpa [ControlRule, Event.port, c.distinct.symm] using step.controls c.receiver

theorem Step.send {c : Channel n} {l : Label}
    (step : Step M k (.data ⟨.send, c, l⟩) s t) :
    s.queue (reverse c) ≠ none ∧
    ∃ xs, s.queue c = some xs ∧ Room k xs ∧ t.queue c = some (xs ++ [l]) := by
  have back := step.queues (reverse c)
  simp [QueueRule] at back
  exact ⟨back.2, by simpa [QueueRule] using step.queues c⟩

theorem Step.recv {c : Channel n} {l : Label}
    (step : Step M k (.data ⟨.receive, c, l⟩) s t) :
    ∃ xs, s.queue c = some (l :: xs) ∧ t.queue c = some xs := by
  simpa [QueueRule] using step.queues c

theorem Step.disconnect {c : Channel n} (step : Step M k (.disconnect c) s t) :
    s.queue c = some [] ∧ t.queue c = none ∧ t.queue (reverse c) = s.queue (reverse c) := by
  have close := step.queues c
  simp [QueueRule] at close
  exact ⟨close.1, close.2, by simpa [QueueRule] using step.queues (reverse c)⟩

end Mpst.Connection
