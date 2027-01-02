import Mpst.CrashStop.Async.Process.Syntax

namespace Mpst.CrashStop.Async.Network

variable {n : Nat} {Label SortName : Type} {V : SortName → Type} {R : Fin n → Prop}
  {s t : Network n Label V} {x : Config n Label SortName} {c : Cfsm.Channel n}

theorem Typed.program (h : Typed s x) {r a} (eq : x.endpoint r = some a) :
    ∃ b, s.program r = some b ∧ Process.Typed b a := by
  have rel := h.roles r
  rw [eq] at rel
  generalize s.program r = b at *
  cases rel with
  | some ht => exact ⟨_, rfl, ht⟩

theorem receive_fidelity (h : Typed s x) {m} (can : Enabled R x (.recv c m)) :
    ∃ t, Reduces R (.recv c m) s t := by
  obtain ⟨_, step⟩ := can
  cases step with
  | recv live head inp =>
    obtain ⟨_, eq, typed⟩ := h.program live
    rw [h.queues] at head
    cases fifo : s.queue c with
    | none => rw [fifo] at head; cases head
    | some queue =>
      rw [fifo] at head
      cases queue with
      | nil => cases head
      | cons v vs =>
        obtain ⟨rfl, _⟩ := List.cons.inj (Option.some.inj head)
        obtain ⟨_, received, _⟩ := typed.receive_ready (message := tag v) inp
        exact ⟨_, .recv eq fifo received⟩

theorem detection_fidelity (h : Typed s x) (can : Enabled R x (.detect c)) :
    ∃ t, Reduces R (.detect c) s t := by
  obtain ⟨_, step⟩ := can
  cases step with
  | detect dead live empty inp =>
    obtain ⟨_, eq, typed⟩ := h.program live
    obtain ⟨_, received, _⟩ := typed.receive_ready (message := signal) inp
    have rel := h.roles c.sender
    rw [dead] at rel
    rw [h.queues] at empty
    exact ⟨_, .detect (by generalize s.program c.sender = v at *; cases rel; rfl) eq (by simpa [eraseQueue] using empty) received⟩

/-- A concrete pending input can react to the head, or to failure once drained. -/
def Responsive (R : Fin n → Prop) (s : Network n Label V) : Prop :=
  ∀ (d : Cfsm.Channel n) {a b offered}, s.program d.receiver = some a →
    Process.Step d.sender offered .receive a b →
    (∀ m rest, s.queue d = some (m :: rest) → ∃ t, Reduces R (.recv d m.erase) s t) ∧
    (s.program d.sender = none → s.queue d = some [] → ∃ t, Reduces R (.detect d) s t)

theorem after_run {trace} (h : Typed s x) (safe : Safe R x) (run : Run (Reduces R) trace s t) :
    Responsive R t := by
  obtain ⟨_, path, typed⟩ := subject_reduction h run
  have ok := safe_property.after_run safe path
  intro d a b offered live inp
  obtain ⟨_, eq, localTyped⟩ := typed.live live
  obtain ⟨_, move, _⟩ := inp.preservation localTyped
  have waiting : Waiting _ d := ⟨_, _, _, _, eq, move⟩
  constructor
  · intro m rest head
    apply receive_fidelity typed
    apply safe_property.head (rest := rest.map Process.Message.erase) ok waiting
    rw [typed.queues, head]
    rfl
  · intro dead empty
    apply detection_fidelity typed
    exact safe_property.recover ok waiting (typed.stopped dead) (by rw [typed.queues, empty]; rfl)

end Mpst.CrashStop.Async.Network
