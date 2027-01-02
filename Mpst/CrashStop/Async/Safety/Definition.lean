import Mpst.CrashStop.Async.Core.Semantics

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t : Config n Label SortName} {φ : Config n Label SortName → Prop}

def Waiting (s : Config n Label SortName) (c : Cfsm.Channel n) : Prop :=
  ∃ a l sorts b, s.endpoint c.receiver = some a ∧
    Scoped.Local.Step .receive c.sender l sorts a b

def Enabled (R : Fin n → Prop) (s : Config n Label SortName) (e : Action n Label SortName) :=
  ∃ t, Step R e s t

structure SafetyProperty (R : Fin n → Prop) (φ : Config n Label SortName → Prop) : Prop where
  head : ∀ {s c m rest}, φ s → Waiting s c → s.queue c = some (m :: rest) →
    Enabled R s (.recv c m)
  recover : ∀ {s c}, φ s → Waiting s c → s.endpoint c.sender = none →
    s.queue c = some [] → Enabled R s (.detect c)
  unfold : ∀ {s r body}, φ s → s.endpoint r = some (.mu body) →
    φ (s.advance r (Scoped.Term.unfold body))
  closed : ∀ {s e t}, φ s → Step R e s t → φ t

def Safe (R : Fin n → Prop) (s : Config n Label SortName) :=
  ∃ φ, SafetyProperty R φ ∧ φ s

theorem SafetyProperty.after_run (inv : SafetyProperty R φ) (ok : φ s) {trace}
    (run : Run (Step R) trace s t) : φ t := by
  induction run with
  | empty => exact ok
  | cons h _ ih => exact ih (inv.closed ok h)

theorem safe_property : SafetyProperty R (Safe (Label := Label) (SortName := SortName) R) where
  head h := by obtain ⟨_, inv, ok⟩ := h; exact inv.head ok
  recover h := by obtain ⟨_, inv, ok⟩ := h; exact inv.recover ok
  unfold h eq := by obtain ⟨_, inv, ok⟩ := h; exact ⟨_, inv, inv.unfold ok eq⟩
  closed h move := by obtain ⟨_, inv, ok⟩ := h; exact ⟨_, inv, inv.closed ok move⟩

def Complete (s : Config n Label SortName) : Prop :=
  Available s ∧ (∀ r, s.endpoint r = none ∨ s.endpoint r = some .end) ∧
    ∀ c, s.queue c = none ∨ s.queue c = some []

def DeadlockFree (R : Fin n → Prop) (s : Config n Label SortName) :=
  Safe R s ∧ ∀ {trace t}, Run (Step R) trace s t → (∀ e, ¬ Enabled R t e) → Complete t

/-- Non-crashing suffix. A finite path is padded by silent repetitions of its last state. -/
structure Path (R : Fin n → Prop) (Label SortName : Type) where
  state : Nat → Config n Label SortName
  event : Nat → Option (Action n Label SortName)
  follows : ∀ i, match event i with
    | none => state (i+1) = state i ∧ event (i+1) = none
    | some e => Step R e (state i) (state (i+1)) ∧ ∀ r, e ≠ .crash r

namespace Path

variable (p : Path R Label SortName)

def Eventually (i : Nat) (e : Action n Label SortName) :=
  ∃ j, i ≤ j ∧ p.event j = some e

structure Fair : Prop where
  send : ∀ i c m, Enabled R (p.state i) (.send c m) → ∃ k, p.Eventually i (.send c k)
  recv : ∀ i c m, Enabled R (p.state i) (.recv c m) → p.Eventually i (.recv c m)
  detect : ∀ i c, Enabled R (p.state i) (.detect c) → p.Eventually i (.detect c)

structure Live : Prop where
  drain : ∀ i c m rest, (p.state i).queue c = some (m :: rest) → p.Eventually i (.recv c m)
  respond : ∀ i c, Waiting (p.state i) c →
    (∃ m, p.Eventually i (.recv c m)) ∨ p.Eventually i (.detect c)

theorem invariant (inv : SafetyProperty R φ) (ok : φ (p.state 0)) (i : Nat) : φ (p.state i) := by
  induction i with
  | zero => exact ok
  | succ i ih =>
    have h := p.follows i
    cases eq : p.event i <;> rw [eq] at h
    · exact h.1.symm ▸ ih
    · exact inv.closed ih h.1

end Path

def Live (R : Fin n → Prop) (s : Config n Label SortName) :=
  Safe R s ∧ ∀ {trace t}, Run (Step R) trace s t →
    ∀ p : Path R Label SortName, p.state 0 = t → p.Fair → p.Live

end Mpst.CrashStop.Async
