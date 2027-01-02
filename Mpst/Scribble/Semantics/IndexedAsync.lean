import Mpst.Scribble.Semantics.Correspondence
import Mpst.Scribble.Lowering.Indexed

namespace Mpst.Scribble

open Scoped Surface.Async

namespace RoleTable

variable (t : RoleTable)

def event (e : Event t.Role) : Event String :=
  ⟨e.direction, t.action e.communication⟩

theorem event_subject (e : Event t.Role) : (t.event e).subject = t.name e.subject := by
  rcases e with ⟨_ | _, _⟩ <;> rfl

theorem event_injective {a b : Event t.Role} (eq : t.event a = t.event b) : a = b := by
  cases a; cases b
  simp only [event, Scoped.Async.Event.mk.injEq] at *
  exact ⟨eq.1, t.action_injective eq.2⟩

theorem subject_ne {a : Event t.Role} {i : t.Role} :
    (t.event a).subject ≠ t.name i ↔ a.subject ≠ i := by
  rw [event_subject]
  exact ⟨fun h eq => h (congrArg t.name eq), fun h eq => h (t.injective eq)⟩

inductive NumbersAsync : {d : Nat} → State String d → State t.Role d → Prop where
  | stop {d : Nat} : NumbersAsync (d := d) .end .end
  | jump {d : Nat} (i : Fin d) : NumbersAsync (.var i) (.var i)
  | send {d : Nat} {s : State String d} {u : State t.Role d} (a : ActionOf t.Role) :
      NumbersAsync s u → NumbersAsync (ready (t.action a) s) (ready a u)
  | pending {d : Nat} {s : State String d} {u : State t.Role d} (a : ActionOf t.Role) :
      NumbersAsync s u → NumbersAsync (Surface.Async.pending (t.action a) s) (Surface.Async.pending a u)
  | choice {d : Nat} {s r : State String d} {u v : State t.Role d} (i : t.Role) :
      NumbersAsync s u → NumbersAsync r v → NumbersAsync (Surface.Async.choice (t.name i) s r) (Surface.Async.choice i u v)
  | loop {d : Nat} {s : State String (d+1)} {u : State t.Role (d+1)} :
      NumbersAsync s u → NumbersAsync (.mu s) (.mu u)

namespace NumbersAsync

variable {t} {d e : Nat} {s r : State String d} {u v : State t.Role d}

theorem rename (h : t.NumbersAsync s u) (f : Fin d → Fin e) : t.NumbersAsync (s.rename f) (u.rename f) := by
  induction h generalizing e with
  | stop => exact .stop
  | jump i => exact .jump _
  | send a _ ih => exact .send a (ih f)
  | pending a _ ih => exact .pending a (ih f)
  | choice i _ _ left right => exact .choice i (left f) (right f)
  | loop _ ih => exact .loop (ih (liftRenaming f))

theorem substitute (h : t.NumbersAsync s u) {f : Fin d → State String e} {g : Fin d → State t.Role e}
    (ok : ∀ i, t.NumbersAsync (f i) (g i)) : t.NumbersAsync (s.substitute f) (u.substitute g) := by
  induction h generalizing e with
  | stop => exact .stop
  | jump i => exact ok i
  | send a _ ih => exact .send a (ih ok)
  | pending a _ ih => exact .pending a (ih ok)
  | choice i _ _ left right => exact .choice i (left ok) (right ok)
  | loop _ ih =>
    apply NumbersAsync.loop
    apply ih
    intro i
    exact Fin.cases (.jump 0) (fun j => (ok j).rename Fin.succ) i

theorem unfold {s : State String (d+1)} {u : State t.Role (d+1)} (h : t.NumbersAsync s u) :
    t.NumbersAsync s.unfold u.unfold := by
  apply h.substitute
  intro i
  exact Fin.cases (.loop h) (fun j => .jump j) i

theorem named {a : Event t.Role} (h : t.NumbersAsync s u) (step : Step a u v) :
    ∃ r, Step (t.event a) s r ∧ t.NumbersAsync r v := by
  induction step generalizing s with
  | send => cases h with | send b tail => exact ⟨_, .send, .pending _ tail⟩
  | receive => cases h with | pending _ tail => exact ⟨_, .receive, tail⟩
  | pass ds dr _ ih =>
    cases h with
    | send b tail =>
      obtain ⟨_, moved, next⟩ := ih tail
      exact ⟨_, .pass (t.subject_ne.mpr ds) (t.subject_ne.mpr dr) moved, .send _ next⟩
  | wait dr _ ih =>
    cases h with
    | pending b tail =>
      obtain ⟨_, moved, next⟩ := ih tail
      exact ⟨_, .wait (t.subject_ne.mpr dr) moved, .pending _ next⟩
  | left eq _ ih =>
    cases h with
    | choice _ left _ =>
      obtain ⟨_, moved, next⟩ := ih left
      exact ⟨_, .left (congrArg t.name eq) moved, next⟩
  | right eq _ ih =>
    cases h with
    | choice _ _ right =>
      obtain ⟨_, moved, next⟩ := ih right
      exact ⟨_, .right (congrArg t.name eq) moved, next⟩
  | both other _ _ ih jh =>
    cases h with
    | choice i left right =>
      obtain ⟨_, l, x⟩ := ih left
      obtain ⟨_, r, y⟩ := jh right
      exact ⟨_, .both (t.subject_ne.mpr other) l r, .choice _ x y⟩
  | unfold _ ih =>
    cases h with
    | loop body =>
      obtain ⟨_, move, next⟩ := ih body.unfold
      exact ⟨_, .unfold move, next⟩

theorem indexed {a : Event String} (h : t.NumbersAsync s u) (step : Step a s r) :
    ∃ b v, t.event b = a ∧ Step b u v ∧ t.NumbersAsync r v := by
  induction step generalizing u with
  | send => cases h with | send b tail => exact ⟨⟨.send, b⟩, _, rfl, .send, .pending b tail⟩
  | receive => cases h with | pending b tail => exact ⟨⟨.receive, b⟩, _, rfl, .receive, tail⟩
  | pass ds dr _ ih =>
    cases h with
    | send b tail =>
      obtain ⟨_, _, rfl, moved, next⟩ := ih tail
      exact ⟨_, _, rfl, .pass (t.subject_ne.mp ds) (t.subject_ne.mp dr) moved, .send b next⟩
  | wait dr _ ih =>
    cases h with
    | pending b tail =>
      obtain ⟨_, _, rfl, moved, next⟩ := ih tail
      exact ⟨_, _, rfl, .wait (t.subject_ne.mp dr) moved, .pending b next⟩
  | left eq _ ih =>
    cases h with
    | choice _ left _ =>
      obtain ⟨⟨_, b⟩, _, same, moved, next⟩ := ih left
      cases same
      exact ⟨_, _, rfl, .left (t.injective eq) moved, next⟩
  | right eq _ ih =>
    cases h with
    | choice _ _ right =>
      obtain ⟨⟨_, b⟩, _, same, moved, next⟩ := ih right
      cases same
      exact ⟨_, _, rfl, .right (t.injective eq) moved, next⟩
  | both other _ _ ih jh =>
    cases h with
    | choice i left right =>
      obtain ⟨_, _, rfl, l, x⟩ := ih left
      obtain ⟨_, _, same, r, y⟩ := jh right
      cases t.event_injective same
      exact ⟨_, _, rfl, .both (t.subject_ne.mp other) l r, .choice i x y⟩
  | unfold _ ih =>
    cases h with
    | loop body =>
      obtain ⟨_, _, same, move, next⟩ := ih body.unfold
      exact ⟨_, _, same, .unfold move, next⟩

theorem index_run {trace} (h : t.NumbersAsync s u) (run : Run Step trace s r) :
    ∃ events v, events.map t.event = trace ∧ Run Step events u v ∧ t.NumbersAsync r v := by
  induction run generalizing u with
  | empty => exact ⟨[], _, rfl, .empty, h⟩
  | cons move _ ih =>
    obtain ⟨a, _, rfl, moved, next⟩ := h.indexed move
    obtain ⟨events, _, rfl, path, final⟩ := ih next
    exact ⟨a :: events, _, rfl, .cons moved path, final⟩

theorem name_run {events} (h : t.NumbersAsync s u) (run : Run Step events u v) :
    ∃ r, Run Step (events.map t.event) s r ∧ t.NumbersAsync r v := by
  induction run generalizing s with
  | empty => exact ⟨_, .empty, h⟩
  | cons move _ ih =>
    obtain ⟨_, moved, next⟩ := h.named move
    obtain ⟨_, path, final⟩ := ih next
    exact ⟨_, .cons moved path, final⟩

end NumbersAsync

theorem Numbers.initial {t : RoleTable} {d} {s : Surface.Source d} {u : Surface.SourceOf t.Role d}
    (h : t.Numbers s u) : t.NumbersAsync (initial s) (initial u) := by
  induction h with
  | stop => exact .stop
  | jump _ => exact .jump _
  | send a _ ih => exact .send a ih
  | choice i _ _ left right => rw [initial_choice, initial_choice]; exact .choice i left right
  | loop _ ih => exact .loop ih

theorem event_list_injective {xs ys : List (Event t.Role)} (h : xs.map t.event = ys.map t.event) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      obtain ⟨eq, tail⟩ := List.cons.inj h
      rw [t.event_injective eq, ih tail]

end RoleTable

namespace IndexedProtocol.From

variable {g : IndexedProtocol} {p : Protocol}

/-- No named event can escape the table, even when it is a pending receive. -/
theorem index_async_trace (h : g.From p) {trace} (run : p.AsyncTraces trace) :
    ∃ events, events.map g.table.event = trace ∧ Scoped.Async.Traces g.type events := by
  obtain ⟨_, _, r, u, found, numbered, translated⟩ := h
  obtain ⟨s, same, _, path⟩ := run
  rw [found] at same
  cases same
  obtain ⟨events, _, eq, moves, _⟩ := numbered.initial.index_run path
  exact ⟨events, eq, (translated.async_traces_iff events).mp ⟨_, moves⟩⟩

theorem async_traces_iff (h : g.From p) (events : List (Event g.table.Role)) :
    p.AsyncTraces (events.map g.table.event) ↔ Scoped.Async.Traces g.type events := by
  constructor
  · intro run
    obtain ⟨_, eq, path⟩ := h.index_async_trace run
    exact g.table.event_list_injective eq ▸ path
  · obtain ⟨_, _, r, u, found, numbered, translated⟩ := h
    rw [← translated.async_traces_iff]
    rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := numbered.initial.name_run run
    exact ⟨r, found, _, path⟩

end IndexedProtocol.From
end Mpst.Scribble
