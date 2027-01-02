import Mpst.Connection.Core.Semantics

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type} {S : Fin n → Type}

variable {M : System n Label S} {s t : Session Label S} {k : Capacity}

def Offers (M : System n Label S) (s : Session Label S) (r : Fin n) (p : Port n Label) :=
  ∃ next, M.step r p (s.ctrl r) next

def Menu (M : System n Label S) (s : Session Label S) (r : Fin n)
    (kind : Label → Port n Label) :=
  (∃ l, Offers M s r (kind l)) ∧ ∀ p, Offers M s r p → ∃ l, p = kind l

/-- An optional participant is inactive only at its original accept menu
    or after termination. An arbitrary blocked input is active. -/
def Inactive (M : System n Label S) (s : Session Label S) (r : Fin n) :=
  M.ended r (s.ctrl r) ∨
    (s.ctrl r = M.start r ∧ ∃ peer, Menu M s r (.accept peer))

def Final (M : System n Label S) (k : Capacity) (s : Session Label S) :=
  ∀ e t, ¬ Step M k e s t

/-- The six local and queue errors of §3.2. Unfinished roles additionally
    depend on finality at the chosen capacity. -/
inductive Fault (M : System n Label S) (s : Session Label S) : Prop where
  | reception (c : Channel n) : Menu M s c.receiver (.recv c.sender) →
      s.queue c = some (l :: xs) → ¬ Offers M s c.receiver (.recv c.sender l) → Fault M s
  | connection (c : Channel n) : ¬ Inactive M s c.receiver →
      Offers M s c.receiver (.accept c.sender l) → s.queue c ≠ none → Fault M s
  | disconnect (c : Channel n) : Offers M s c.receiver (.disconnect c.sender) →
      s.queue c ≠ some [] → Fault M s
  | unconnected (c : Channel n) : Offers M s c.receiver (.recv c.sender l) →
      s.queue c = none → Fault M s
  | synchronisation (c : Channel n) : Offers M s c.sender (.request c.receiver l) →
      Menu M s c.receiver (.accept c.sender) →
      ¬ Offers M s c.receiver (.accept c.sender l) → Fault M s
  | orphan (c : Channel n) : Inactive M s c.receiver → s.queue c = some (l :: xs) → Fault M s

def Error (M : System n Label S) (k : Capacity) (s : Session Label S) :=
  Fault M s ∨ (Final M k s ∧ ∃ r, ¬ Inactive M s r)

def Safe (M : System n Label S) (k : Capacity) :=
  ∀ ⦃s⦄, Reach M k (initial M) s → ¬ Error M k s

def Without (M : System n Label S) (k : Capacity) (r : Fin n) (s t : Session Label S) :=
  ∃ trace, Run (Step M k) trace s t ∧ ∀ e ∈ trace, ¬ e.Subject r

theorem Without.unchanged {r} (path : Without M k r s t) : t.ctrl r = s.ctrl r := by
  obtain ⟨_, run, idle⟩ := path
  induction run with
  | empty => rfl
  | cons step _ ih =>
    exact (ih (fun _ mem => idle _ (.tail _ mem))).trans (step.idle (idle _ (.head _)))

/-- Progress is existential. Each pending channel can drain without another
    action by its sender. The witnesses may differ between channels. -/
structure ProgressAt (M : System n Label S) (k : Capacity) (s : Session Label S) : Prop where
  role : ∀ r, ¬ Inactive M s r → ∃ t e u, Reach M k s t ∧ e.Subject r ∧ Step M k e t u
  connect : ∀ (c : Channel n) l, Offers M s c.sender (.request c.receiver l) →
    ∃ t, Without M k c.sender s t ∧ Offers M t c.receiver (.accept c.sender l)
  drain : ∀ c : Channel n, ∃ t, Without M k c.sender s t ∧ (t.queue c = none ∨ t.queue c = some [])

def Progress (M : System n Label S) (k : Capacity) :=
  ∀ ⦃s⦄, Reach M k (initial M) s → ProgressAt M k s

theorem ProgressAt.finished (progress : ProgressAt M k s) (stuck : Final M k s) :
    ∀ r, Inactive M s r := by
  intro r
  apply Classical.byContradiction
  intro active
  obtain ⟨_, e, _, ⟨trace, run⟩, _, step⟩ := progress.role r active
  cases run with
  | empty => exact stuck e _ step
  | cons first => exact stuck _ _ first

theorem Safe.final (safe : Safe M k) (path : Reach M k (initial M) s) (stuck : Final M k s) :
    (∀ r, Inactive M s r) ∧ ∀ c, s.queue c = none ∨ s.queue c = some [] := by
  have done (r) : Inactive M s r :=
    Classical.byContradiction fun active => safe path (.inr ⟨stuck, r, active⟩)
  refine ⟨done, ?_⟩
  intro c
  cases eq : s.queue c with
  | none => exact .inl rfl
  | some xs =>
    cases xs with
    | nil => exact .inr rfl
    | cons => exact (safe path (.inl (.orphan c (done _) eq))).elim

end Mpst.Connection
