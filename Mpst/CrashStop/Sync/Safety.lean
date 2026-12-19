import Mpst.CrashStop.Sync.Semantics

namespace Mpst.CrashStop.Sync

open Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}
  {p : Policy n Label} {s u : Programs n Label Value} {t : Types n Label SortName}
  {φ : Types n Label SortName → Prop}

def AllTyped (s : Programs n Label Value) (t : Types n Label SortName) : Prop :=
  ∀ i, Option.Rel Typed (s i) (t i)

theorem AllTyped.live (h : AllTyped s t) {i a} (eq : s i = some a) :
    ∃ b, t i = some b ∧ Typed a b := by
  have typed := h i
  rw [eq] at typed
  generalize t i = x at *
  cases typed with
  | some ht => exact ⟨_, rfl, ht⟩

theorem AllTyped.stopped (h : AllTyped s t) {i} (eq : s i = none) : t i = none := by
  have typed := h i
  rw [eq] at typed
  generalize t i = x at *
  cases typed
  rfl

theorem AllTyped.update (h : AllTyped s t) (i : Fin n) {a b} (typed : Option.Rel Typed a b) :
    AllTyped (put s i a) (put t i b) := by
  intro j
  by_cases e : j = i
  · simpa [put, e] using typed
  · simpa [put, e] using h j

theorem step_preservation {e} (move : step p e s u) (h : AllTyped s t) :
    ∃ v, typeStep p (erase e) t v ∧ AllTyped u v := by
  cases move with
  | deliver ordinary a b send recv =>
    obtain ⟨_, ha, ta⟩ := h.live a
    obtain ⟨_, hb, tb⟩ := h.live b
    obtain ⟨_, out, ta'⟩ := send.preservation ta
    obtain ⟨_, inp, tb'⟩ := recv.preservation tb
    exact ⟨_, .deliver ordinary ha hb out inp, (h.update _ (.some ta')).update _ (.some tb')⟩
  | loss ordinary a b send =>
    obtain ⟨_, ha, ta⟩ := h.live a
    obtain ⟨_, out, ta'⟩ := send.preservation ta
    exact ⟨_, .loss ordinary ha (h.stopped b) out, h.update _ (.some ta')⟩
  | crash unreliable a active =>
    obtain ⟨_, ha, ta⟩ := h.live a
    exact ⟨_, .crash unreliable ha (fun ended => active (ta.terminates ended)), h.update _ .none⟩
  | detect reserved empty a b recv =>
    obtain ⟨_, hb, tb⟩ := h.live b
    obtain ⟨_, inp, tb'⟩ := recv.preservation tb
    exact ⟨_, .detect (m := _) reserved empty (h.stopped a) hb inp, h.update _ (.some tb')⟩

/-- Definition 8 with the reserved-label restrictions checked at each reachable head. -/
structure Compatible (p : Policy n Label) (t : Types n Label SortName) : Prop where
  labels : ∀ {i a d r l sorts next}, t i = some a →
    Scoped.Local.Step d r l sorts a next → p.recovery = some l → d = .receive ∧ sorts = []
  facing : ∀ (c : Cfsm.Channel n) {a b l sorts a' k args b'},
    t c.sender = some a → t c.receiver = some b →
    Scoped.Local.Step .send c.receiver l sorts a a' →
    Scoped.Local.Step .receive c.sender k args b b' →
    ∃ next, Scoped.Local.Step .receive c.sender l sorts b next
  recovery : ∀ (c : Cfsm.Channel n) {b k args b'},
    t c.sender = none → t c.receiver = some b →
    Scoped.Local.Step .receive c.sender k args b b' →
    ∃ l next, p.recovery = some l ∧ Scoped.Local.Step .receive c.sender l [] b next

structure SafetyProperty (p : Policy n Label) (φ : Types n Label SortName → Prop) : Prop where
  holds : ∀ {t}, φ t → Compatible p t
  closed : ∀ {e t u}, φ t → typeStep p e t u → φ u

def Safe (p : Policy n Label) (t : Types n Label SortName) : Prop :=
  ∃ φ, SafetyProperty p φ ∧ φ t

theorem subject_reduction (inv : SafetyProperty p φ) (ok : φ t) (h : AllTyped s t)
    {trace} (run : Run (step p) trace s u) :
    ∃ v, Run (typeStep p) (trace.map erase) t v ∧ φ v ∧ AllTyped u v := by
  induction run generalizing t with
  | empty => exact ⟨_, .empty, ok, h⟩
  | cons move _ ih =>
    obtain ⟨_, m, typed⟩ := step_preservation move h
    obtain ⟨_, tail, valid, final⟩ := ih (inv.closed ok m) typed
    exact ⟨_, .cons m tail, valid, final⟩

/-- Both facing actions can actually reduce, including detection by the receiver. -/
structure Responsive (p : Policy n Label) (s : Programs n Label Value) : Prop where
  facing : ∀ (c : Cfsm.Channel n) {a b m offered a' b'},
    s c.sender = some a → s c.receiver = some b →
    Process.Step c.receiver m .send a a' → Process.Step c.sender offered .receive b b' →
    ∃ next, step p (.transmit c m) s next
  recovery : ∀ (c : Cfsm.Channel n) {b offered b'},
    s c.sender = none → s c.receiver = some b →
    Process.Step c.sender offered .receive b b' → ∃ next, step p (.detect c) s next

theorem Safe.after_run (safe : Safe p t) (typed : AllTyped s t)
    {trace} (run : Run (step p) trace s u) : Responsive p u := by
  obtain ⟨_, inv, ok⟩ := safe
  obtain ⟨_, _, valid, h⟩ := subject_reduction inv ok typed run
  have compatible := inv.holds valid
  constructor
  · intro c a b m offered a' b' ha hb send recv
    obtain ⟨_, x, ta⟩ := h.live ha
    obtain ⟨_, y, tb⟩ := h.live hb
    obtain ⟨_, out, _⟩ := send.preservation ta
    obtain ⟨_, inp, _⟩ := recv.preservation tb
    obtain ⟨_, accepts⟩ := compatible.facing c x y out inp
    obtain ⟨_, received, _⟩ := tb.receive_ready (message := m) accepts
    have ordinary : p.recovery ≠ some m.label := by
      intro eq
      cases (compatible.labels x out eq).1
    exact ⟨_, .deliver ordinary ha hb send received⟩
  · intro c b offered b' ha hb recv
    obtain ⟨_, y, tb⟩ := h.live hb
    obtain ⟨_, inp, _⟩ := recv.preservation tb
    obtain ⟨l, _, reserved, accepts⟩ := compatible.recovery c (h.stopped ha) y inp
    obtain ⟨_, received, _⟩ := tb.receive_ready (message := ⟨l, [], ()⟩) accepts
    exact ⟨_, .detect (m := (⟨l, [], ()⟩ : Message Label Value)) reserved rfl ha hb received⟩

end Mpst.CrashStop.Sync
