import Mpst.Connection.Analysis.Capacity

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {L : Type} {S : Fin n → Type}
  {M : System n L S} {s t u : Session L S} {a : Event n L}
  {c : Channel n} {l : L} {r : Fin n}

abbrev input (c : Channel n) (l : L) : Event n L := .data ⟨.receive, c, l⟩

@[simp] theorem input_subject : (input c l).Subject r ↔ r = c.receiver := by
  by_cases h : r = c.receiver <;> simp [Event.Subject, Event.port, Cfsm.Event.subject, h]

/-- A forced input has no competing action at its receiver, and consuming
    the head determines the receiver's successor. -/
structure Ready (M : System n L S) (s : Session L S) (c : Channel n) (l : L) : Prop where
  active : ¬ Inactive M s c.receiver
  accepts : Offers M s c.receiver (.recv c.sender l)
  only : ∀ p, Offers M s c.receiver p → ∃ m, p = .recv c.sender m
  unique : ∀ {x y}, M.step c.receiver (.recv c.sender l) (s.ctrl c.receiver) x →
    M.step c.receiver (.recv c.sender l) (s.ctrl c.receiver) y → x = y

theorem Ready.transport (ready : Ready M s c l) (h : t.ctrl c.receiver = s.ctrl c.receiver) :
    Ready M t c l := by
  rcases ready with ⟨active, accepts, only, unique⟩
  constructor <;> simp only [Inactive, Menu, Offers, h] at * <;> assumption

theorem input_ctrl {k} (step : Step M k (input c l) s t) :
    M.step c.receiver (.recv c.sender l) (s.ctrl c.receiver) (t.ctrl c.receiver) := by
  simpa [ControlRule, input, Event.port, Cfsm.Event.subject] using step.controls c.receiver

theorem Ready.consume {xs} (ready : Ready M s c l) (q : s.queue c = some (l :: xs))
    (k : Capacity) : ∃ v, Step M k (input c l) s v := by
  obtain ⟨x, ok⟩ := ready.accepts
  let ctrl (r : Fin n) : S r := if h : r = c.receiver then h.symm ▸ x else s.ctrl r
  let qs := fun d => if d = c then some xs else s.queue d
  refine ⟨⟨ctrl, qs⟩, fun r => ?_, fun d => ?_⟩
  · by_cases h : r = c.receiver
    · subst r; simpa [ControlRule, input, Event.port, Cfsm.Event.subject, ctrl] using ok
    · simp [ControlRule, Event.port, Cfsm.Event.subject, ctrl, h]
  · by_cases h : d = c <;> simp [QueueRule, h, qs, q]

private theorem port_input (eq : a.port c.receiver = some (.recv c.sender l)) :
    a = input c l := by
  match a with
  | .connect .. | .disconnect .. | .data ⟨.send, _, _⟩ =>
    simp [Event.port] at eq <;> split at eq <;> simp_all
  | .data ⟨.receive, d, m⟩ =>
    simp [Event.port, Cfsm.Event.subject] at eq
    grind [Channel]

theorem Ready.forced {k} (ready : Ready M s c l) (first : Step M k (input c l) s t)
    (other : Step M k a s u) (acts : a.Subject c.receiver) : u = t := by
  obtain ⟨p, eq⟩ : ∃ p, a.port c.receiver = some p := Option.ne_none_iff_exists'.mp acts
  obtain ⟨m, rfl⟩ := ready.only p ⟨_, by simpa [ControlRule, eq] using other.controls c.receiver⟩
  have same := port_input eq
  subst a
  obtain ⟨xs, head, tail⟩ := first.recv
  obtain ⟨ys, head', tail'⟩ := other.recv
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (head.symm.trans head')).symm
  have ctrl : u.ctrl = t.ctrl := by
    funext r
    by_cases h : r = c.receiver
    · subst r; exact ready.unique (input_ctrl other) (input_ctrl first)
    · exact (other.idle (by simpa)).trans (first.idle (by simpa)).symm
  have qs : u.queue = t.queue := by
    funext d
    by_cases h : d = c
    · subst d; exact tail'.trans tail.symm
    · have x := first.queues d
      have y := other.queues d
      simp [QueueRule, h] at x y
      exact y.trans x.symm
  cases t; cases u; simp_all

/-- Removing the head of a nonempty queue commutes with another actor's
    operation, even when it appends to this queue or tests the reverse link. -/
private theorem pop_diamond {xs : List L} {q : Buffer L}
    (idle : ¬ a.Subject c.receiver) (step : QueueRule none a c (some (l :: xs)) q) :
    ∃ ys, q = some (l :: ys) ∧ QueueRule none a c (some xs) (some ys) ∧
      (xs ≠ [] → ys ≠ []) := by
  match a with
  | .connect b m =>
    simp only [QueueRule] at step ⊢
    split at step <;> simp_all
  | .disconnect b =>
    simp only [QueueRule] at step ⊢
    split at step <;> simp_all
  | .data ⟨.receive,b,m⟩ =>
    have h : c ≠ b := by rintro rfl; exact idle (input_subject.mpr rfl)
    simp [QueueRule, h] at step ⊢
    exact ⟨_, step, rfl, id⟩
  | .data ⟨.send,b,m⟩ =>
    by_cases h : c = b
    · subst b; simp [QueueRule, Room] at step ⊢; simp [step]
    · simp [QueueRule, h] at step ⊢
      exact ⟨_, step, rfl, id⟩

theorem pop_commute {xs : List L} (first : Step M none (input c l) s t)
    (tail : t.queue c = some xs) (step : Step M none a s u) (idle : ¬ a.Subject c.receiver) :
    ∃ v, Step M none a t v ∧ Step M none (input c l) u v ∧
      (xs ≠ [] → v.queue c ≠ some []) := by
  obtain ⟨_, head, after⟩ := first.recv
  cases Option.some.inj (after.symm.trans tail)
  have atC := step.queues c
  rw [head] at atC
  obtain ⟨ys, start, finish, keeps⟩ := pop_diamond idle atC
  let ctrl (r : Fin n) := if r = c.receiver then t.ctrl r else u.ctrl r
  let qs (d : Channel n) := if d = c then some ys else u.queue d
  refine ⟨⟨ctrl, qs⟩, ⟨fun r => ?_, fun d => ?_⟩, ⟨fun r => ?_, fun d => ?_⟩, ?_⟩
  · by_cases h : r = c.receiver
    · subst r
      have off : a.port c.receiver = none := Classical.byContradiction idle
      simp [ControlRule, ctrl, off]
    · have same := first.idle (r := r) (by simpa)
      simpa only [ctrl, h, ↓reduceIte, same] using step.controls r
  · by_cases h : d = c
    · subst d; simpa only [qs, ↓reduceIte, tail] using finish
    · have same : t.queue d = s.queue d := by simpa [QueueRule, h] using first.queues d
      simpa only [qs, h, ↓reduceIte, same] using step.queues d
  · by_cases h : r = c.receiver
    · subst r
      simpa only [ctrl, ↓reduceIte, step.idle idle] using first.controls c.receiver
    · simp [ControlRule, ctrl, Event.port, Cfsm.Event.subject, h]
  · by_cases h : d = c <;> simp [QueueRule, qs, h, start]
  · simpa [qs] using keeps

end Mpst.Connection
