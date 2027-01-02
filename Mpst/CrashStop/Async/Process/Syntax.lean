import Mpst.CrashStop.Async.Safety.Definition
import Mpst.Process.Core.Network

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {V : SortName → Type} {R : Fin n → Prop}

abbrev Program (n : Nat) (Label : Type) {SortName : Type} (V : SortName → Type) :=
  Process.Proc (Fin n) (Option Label) V 0

/-- Only data can enter a FIFO. Recovery is a local input with an empty payload. -/
def tag (m : Process.Message Label V) : Process.Message (Option Label) V :=
  ⟨some m.label, m.sorts, m.payload⟩

def signal : Process.Message (Option Label) V := ⟨none, [], ()⟩

structure Network (n : Nat) (Label : Type) {SortName : Type} (V : SortName → Type) where
  program : Fin n → Option (Program n Label V)
  queue : Cfsm.Channel n → Option (List (Process.Message Label V))

namespace Network

variable {s t : Network n Label V} {x y : Config n Label SortName}

def advance (s : Network n Label V) (r : Fin n) (a : Program n Label V) :=
  { s with program := replaceAt s.program r (some a) }

def write (s : Network n Label V) (c : Cfsm.Channel n) (q : Option (List (Process.Message Label V))) :=
  { s with queue := replaceAt s.queue c q }

def fail (s : Network n Label V) (r : Fin n) : Network n Label V :=
  ⟨replaceAt s.program r none, fun d => if d.receiver = r then none else s.queue d⟩

/-- Values remain in the network. The observable action erases only the payload. -/
inductive Reduces (R : Fin n → Prop) :
    Action n Label SortName → Network n Label V → Network n Label V → Prop where
  | send {s : Network n Label V} {c : Cfsm.Channel n} {a b} {m : Process.Message Label V} :
      s.program c.sender = some a → Process.Step c.receiver (tag m) .send a b →
      Reduces R (.send c m.erase) s ((s.advance c.sender b).write c
        ((s.queue c).map (· ++ [m])))
  | recv {s : Network n Label V} {c : Cfsm.Channel n} {a b rest} {m : Process.Message Label V} :
      s.program c.receiver = some a → s.queue c = some (m :: rest) →
      Process.Step c.sender (tag m) .receive a b →
      Reduces R (.recv c m.erase) s ((s.advance c.receiver b).write c (some rest))
  | crash {s : Network n Label V} {r a} : ¬ R r → s.program r = some a →
      ¬ Process.Terminates a → Reduces R (.crash r) s (s.fail r)
  | detect {s : Network n Label V} {c : Cfsm.Channel n} {a b} :
      s.program c.sender = none → s.program c.receiver = some a →
      s.queue c = some [] → Process.Step c.sender signal .receive a b →
      Reduces R (.detect c) s (s.advance c.receiver b)

def eraseQueue (q : Option (List (Process.Message Label V))) := q.map (List.map Process.Message.erase)

structure Typed (s : Network n Label V) (x : Config n Label SortName) : Prop where
  roles : ∀ i, Option.Rel Process.Typed (s.program i) (x.endpoint i)
  queues : ∀ c, x.queue c = eraseQueue (s.queue c)

theorem Typed.live (h : Typed s x) {r a} (eq : s.program r = some a) :
    ∃ b, x.endpoint r = some b ∧ Process.Typed a b := by
  have rel := h.roles r
  rw [eq] at rel
  generalize x.endpoint r = b at *
  cases rel with
  | some ht => exact ⟨_, rfl, ht⟩

theorem Typed.stopped (h : Typed s x) {r} (eq : s.program r = none) : x.endpoint r = none := by
  have rel := h.roles r
  rw [eq] at rel
  generalize x.endpoint r = b at *
  cases rel
  rfl

theorem Typed.advance (h : Typed s x) (r : Fin n) {a b} (ok : Process.Typed a b) :
    Typed (s.advance r a) (x.advance r b) := by
  refine ⟨?_, h.queues⟩
  intro i
  by_cases eq : i = r
  · simp [Network.advance, Config.advance, replaceAt, eq]
    exact ok
  · simpa [Network.advance, Config.advance, replaceAt, eq] using h.roles i

theorem Typed.write (h : Typed s x) (c : Cfsm.Channel n) {q u} (ok : u = eraseQueue q) :
    Typed (s.write c q) (x.write c u) := by
  refine ⟨h.roles, ?_⟩
  intro d
  by_cases eq : d = c <;> simp [Network.write, Config.write, replaceAt, eq, ok, h.queues]

theorem Typed.fail (h : Typed s x) (r : Fin n) : Typed (s.fail r) (x.fail r) := by
  constructor
  · intro i
    by_cases eq : i = r
    · simp [Network.fail, Config.fail, replaceAt, eq]
    · simpa [Network.fail, Config.fail, replaceAt, eq] using h.roles i
  · intro d
    by_cases eq : d.receiver = r <;> simp [Network.fail, Config.fail, eq, h.queues, eraseQueue]

theorem preservation {e} (h : Typed s x) (move : Reduces R e s t) :
    ∃ y, Step R e x y ∧ Typed t y := by
  cases move with
  | @send _ c a b m live out =>
    obtain ⟨_, eq, typed⟩ := h.live live
    obtain ⟨_, sent, next⟩ := out.preservation typed
    refine ⟨_, .send eq sent, (h.advance _ next).write _ ?_⟩
    rw [h.queues]
    cases s.queue c <;> simp [eraseQueue]
  | @recv _ c _ _ rest m live head inp =>
    obtain ⟨_, eq, typed⟩ := h.live live
    obtain ⟨_, received, next⟩ := inp.preservation typed
    have fifo := h.queues c
    rw [head] at fifo
    exact ⟨_, .recv (rest := rest.map Process.Message.erase) eq fifo received, (h.advance _ next).write _ rfl⟩
  | crash unreliable live active =>
    obtain ⟨_, eq, typed⟩ := h.live live
    exact ⟨_, .crash unreliable eq (fun done => active (typed.terminates done)), h.fail _⟩
  | detect dead live empty inp =>
    obtain ⟨_, eq, typed⟩ := h.live live
    obtain ⟨_, received, next⟩ := inp.preservation typed
    exact ⟨_, .detect (h.stopped dead) eq (by rw [h.queues, empty]; rfl) received, h.advance _ next⟩

theorem subject_reduction {trace} (h : Typed s x) (run : Run (Reduces R) trace s t) :
    ∃ y, Run (Step R) trace x y ∧ Typed t y := by
  induction run generalizing x with
  | empty => exact ⟨_, .empty, h⟩
  | cons head _ ih =>
    obtain ⟨_, step, typed⟩ := preservation h head
    obtain ⟨_, rest, final⟩ := ih typed
    exact ⟨_, .cons step rest, final⟩

end Network
end Mpst.CrashStop.Async
