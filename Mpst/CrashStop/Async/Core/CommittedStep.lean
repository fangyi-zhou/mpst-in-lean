import Mpst.CrashStop.Async.Core.Committed

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {c : Scoped.Channel (Fin n)} {j : Nat}

def Ordinary (e : Action n Label SortName) := ∀ r, e ≠ .crash r

/-- Ignore occurrences in discarded branches and the sender annotation of
    messages already in flight. A waiting receiver is still active. -/
def Active (r : Fin n) (g : Runtime n Label SortName 0) :=
  ∃ visible, focus r g = some visible ∧ Scoped.Async.Association.hasActingParticipant r visible

/-- Only communication travels through a context. A failure removes the
    participant throughout the session in one step. -/
inductive Reduces (R : Fin n → Prop) (f : Failed n) :
    Action n Label SortName → Runtime n Label SortName 0 → Runtime n Label SortName 0 → Prop where
  | action : Ordinary e → f (subject e) = false → Move .selectedOnly R f e g h →
      Reduces R f e g h
  | failure : ¬ R r → f r = false → Active r g → remove f r g = some h →
      Reduces R f (.crash r) g h

def transition (R : Fin n → Prop) (e : Action n Label SortName)
    (s t : Failed n × Runtime n Label SortName 0) :=
  Reduces R s.1 e s.2 t.2 ∧ t.1 = after s.1 e

variable {e : Action n Label SortName} {g h : Runtime n Label SortName 0}

/-- Lift a one-step invariant over the global type and its failure map. -/
theorem transition.invariant
    (P : Failed n → Runtime n Label SortName 0 → Prop)
    (preserve : ∀ {f g e h}, P f g → Reduces R f e g h → P (after f e) h)
    {trace} {s t : Failed n × Runtime n Label SortName 0}
    (path : Run (transition R) trace s t) (initial : P s.1 s.2) : P t.1 t.2 := by
  induction path with
  | empty => exact initial
  | cons step _ ih =>
    apply ih
    rw [step.2]
    exact preserve initial step.1

theorem failure_iff {r} : Reduces R f (.crash r) g h ↔
    ¬ R r ∧ f r = false ∧ Active r g ∧ remove f r g = some h := by
  constructor
  · intro move
    cases move with
    | action ordinary => exact (ordinary _ rfl).elim
    | failure u a b d => exact ⟨u, a, b, d⟩
  · rintro ⟨u, a, b, d⟩
    exact .failure u a b d

private theorem replace_selected {l args} {gs : Menu n Label SortName 0}
    (pos : Scoped.Async.At l args g j gs) (move : Move .selectedOnly R f e g h) :
    ∃ hs, One .selectedOnly R f e j gs hs ∧ Scoped.Async.At l args h j hs := by
  induction pos with
  | here => exact ⟨_, .here move, .here⟩
  | there _ ih =>
    obtain ⟨_, update, index⟩ := ih
    exact ⟨_, .there update, .there index⟩

/-- The receiver is the sole ordering barrier. The selected index and menu
    labels are unchanged, and no move is required in discarded branches. -/
theorem lift_pending {l args first sorts next rest}
    (pos : Scoped.Async.At l args g j (.cons first sorts next rest))
    (ordinary : Ordinary e) (other : subject e ≠ c.receiver) (move : Reduces R f e g h) :
    ∃ next' rest', Reduces R f e (.branch (.pending c j) first sorts next rest)
        (.branch (.pending c j) first sorts next' rest') ∧
      Scoped.Async.At l args h j (.cons first sorts next' rest') := by
  cases move with
  | failure => exact (ordinary _ rfl).elim
  | action _ alive step =>
    obtain ⟨_, update, index⟩ := replace_selected pos step
    cases update with
    | here head => exact ⟨_, _, .action ordinary alive (.selected other rfl (.here head)), index⟩
    | there tail => exact ⟨_, _, .action ordinary alive (.selected other rfl (.there tail)), index⟩

theorem nonreceiver_step [DecidableEq Label] [DecidableEq SortName]
    {l args first sorts next rest}
    (pos : Scoped.Async.At l args g j (.cons first sorts next rest))
    (ordinary : Ordinary e) (other : subject e ≠ c.receiver) (move : Reduces R f e g h) :
    ∃ u, Reduces R f e (.branch (.pending c j) first sorts next rest) u ∧
      ∀ r, r ≠ c.receiver →
        project r (.branch (.pending c j) first sorts next rest) = project r g ∧
        project r u = project r h := by
  obtain ⟨_, _, lifted, selected⟩ := lift_pending pos ordinary other move
  exact ⟨_, lifted, fun _ nr => ⟨pending_eq nr pos, pending_eq nr selected⟩⟩

theorem receiver_barrier {first sorts next rest}
    (move : Reduces R f e (.branch (.pending c j) first sorts next rest) h)
    (ordinary : Ordinary e) (actor : subject e = c.receiver) :
    (∃ m, e = .recv (channel c) m) ∨ e = .detect (channel c) := by
  cases move with
  | failure => exact (ordinary _ rfl).elim
  | action _ _ step =>
    cases step with
    | recv => exact .inl ⟨_, rfl⟩
    | detect => exact .inr rfl
    | crash => exact (ordinary _ rfl).elim
    | selected ne | pending ne => exact (ne actor).elim

end Mpst.CrashStop.Async.Protocol.Committed
