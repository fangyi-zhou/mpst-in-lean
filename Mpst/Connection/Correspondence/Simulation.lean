import Mpst.Connection.Core.Global

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

def Related (g : Global n L 0) (ls : Fin n → Local n L 0) (k : Capacity)
    (x : State n L) (s : Network n L) :=
  Compatible g x.history ∧ x.queue = s.queue ∧
    Run (Step (endpoints ls) k) x.history (initial (endpoints ls)) s

theorem related_start : Related g ls k start (initial (endpoints ls)) :=
  ⟨⟨[], .stop, fun _ => ⟨[], rfl⟩⟩, rfl, .empty⟩

def Forward (g : Global n L 0) (ls : Fin n → Local n L 0) (k : Capacity) :=
  ∀ ⦃x s a y⦄, Related g ls k x s → Move g k a x y →
    ∃ t, Step (endpoints ls) k a s t ∧ Related g ls k y t

def Backward (g : Global n L 0) (ls : Fin n → Local n L 0) (k : Capacity) :=
  ∀ ⦃x s a t⦄, Related g ls k x s → Step (endpoints ls) k a s t →
    ∃ y, Move g k a x y ∧ Related g ls k y t

def Accepted (ls : Fin n → Local n L 0) (es : List (Event n L)) :=
  ∀ r, ∃ t, Run LocalStep (observed r es) (ls r) t

theorem realize {q} (wire : Run (Wire k) tr (fun _ => none) q) (h : Accepted ls tr) :
    ∃ s, Run (Step (endpoints ls) k) tr (initial (endpoints ls)) s :=
  ⟨⟨fun r => (h r).choose, q⟩, sessions.mpr ⟨wire, fun r => (h r).choose_spec⟩⟩

theorem forward_path (f : Forward g ls k) {q} (wire : Run (Wire k) tr (fun _ => none) q)
    (path : Compatible g tr) : Accepted ls tr := by
  suffices ∀ {x y : State n L} {es} {s}, Run (Move g k) es x y → Related g ls k x s →
      ∃ t, Related g ls k y t by
    obtain ⟨t, _, _, run⟩ := this (initial_moves.mpr ⟨path, wire⟩) related_start
    exact fun r => ⟨_, (sessions.mp run).2 r⟩
  intro x y es s run
  induction run generalizing s with
  | empty => exact fun h => ⟨_, h⟩
  | cons step _ ih =>
    intro h
    obtain ⟨_, _, rel⟩ := f h step
    exact ih rel

theorem backward_path (b : Backward g ls k) {q} (wire : Run (Wire k) tr (fun _ => none) q)
    (acc : Accepted ls tr) : Compatible g tr := by
  suffices ∀ {s t : Network n L} {es} {x}, Run (Step (endpoints ls) k) es s t →
      Related g ls k x s → Compatible g (x.history ++ es) by
    obtain ⟨_, run⟩ := realize wire acc
    exact this run related_start
  intro s t es x run
  induction run generalizing x with
  | empty => intro h; simpa using h.1
  | cons step _ ih =>
    intro h
    obtain ⟨_, move, rel⟩ := b h step
    simpa [move.record] using ih rel

theorem backward_iff : Backward g ls k ↔ ∀ {es q}, Run (Wire k) es (fun _ => none) q →
    Accepted ls es → Compatible g es := by
  refine ⟨fun b => fun {_ _} => backward_path b, ?_⟩
  intro incl x s a t h step
  have run := h.2.2.append (.cons step .empty)
  obtain ⟨wire, roles⟩ := sessions.mp run
  have path := incl wire (fun r => ⟨_, roles r⟩)
  exact ⟨⟨_, t.queue⟩, ⟨rfl, path, by rw [h.2.1]; exact step.queues⟩, path, rfl, run⟩

variable [DecidableEq L]

private theorem selected {u : Local n L 0} {p us}
    (sel : Scoped.Branches.Selects p [] u us) (ok : us.distinctAlternatives) :
    u.distinctLabels := by
  induction sel with
  | here => exact (Bool.and_eq_true_iff.mp ok).1
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem deterministic {p} {u v w : Local n L 0} (one : LocalStep p u v)
    (ok : u.distinctLabels) (two : LocalStep p u w) : v = w ∧ v.distinctLabels := by
  induction one with
  | choose sel =>
    cases two; rename_i other
    simp only [Scoped.Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨sel.unique other ok.1.1, selected sel (Bool.and_eq_true_iff.mpr ⟨ok.1.2, ok.2⟩)⟩
  | unfold _ ih =>
    cases two; rename_i other
    exact ih (Scoped.Term.distinctLabels_unfold (by simpa [Scoped.Term.distinctLabels] using ok)) other

theorem unique {es} {u v w : Local n L 0} (one : Run LocalStep es u v)
    (ok : u.distinctLabels) (two : Run LocalStep es u w) : v = w := by
  induction one with
  | empty => cases two; rfl
  | cons step _ ih =>
    cases two; rename_i other tail
    obtain ⟨rfl, good⟩ := deterministic step ok other
    exact ih good tail

theorem forward_iff_of_distinct (valid : ∀ r, (ls r).distinctLabels) :
    Forward g ls k ↔ ∀ {es q}, Run (Wire k) es (fun _ => none) q →
      Compatible g es → Accepted ls es := by
  refine ⟨fun f => fun {_ _} => forward_path f, ?_⟩
  intro incl x s a y h move
  obtain ⟨past, roles⟩ := sessions.mp h.2.2
  have wire := move.wire
  rw [h.2.1] at wire
  have all := past.append (.cons wire .empty)
  have acc := incl all (move.record ▸ move.path)
  obtain ⟨t, run⟩ := realize all acc
  obtain ⟨m, before, after⟩ := Run.split_append x.history run
  have same : s.ctrl = m.ctrl := by
    funext r
    exact unique (roles r) (valid r) ((sessions.mp before).2 r)
  cases after; rename_i step rest
  cases rest
  let u : Network n L := ⟨t.ctrl, y.queue⟩
  have step' : Step (endpoints ls) k a s u := by
    refine ⟨fun r => ?_, wire⟩
    rw [same]
    exact step.controls r
  exact ⟨u, step', move.path, rfl, by rw [move.record]; exact h.2.2.append (.cons step' .empty)⟩

theorem forward_iff (compiled : compile g = some (endpoints ls)) :
    Forward g ls k ↔ ∀ {es q}, Run (Wire k) es (fun _ => none) q →
      Compatible g es → Accepted ls es :=
  forward_iff_of_distinct fun r => (project_valid ((compile_iff.mp compiled).2.2 r)).2

theorem correspondence_iff (compiled : compile g = some (endpoints ls)) :
    Forward g ls k ∧ Backward g ls k ↔
      ∀ {es q}, Run (Wire k) es (fun _ => none) q → (Compatible g es ↔ Accepted ls es) := by
  rw [forward_iff compiled, backward_iff]
  exact ⟨fun h {_ _} wire => ⟨h.1 wire, h.2 wire⟩,
    fun h => ⟨fun {_ _} wire => (h wire).mp, fun {_ _} wire => (h wire).mpr⟩⟩

end Mpst.Connection.Choreography
