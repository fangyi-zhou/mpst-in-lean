import Mpst.CrashStop.Async.Safety.Reducibility

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t x y : Config n Label SortName}

/-- Definition 15 tests syntactic end. A subtype may introduce vacuous
    recursion, so that convention needs an explicit normal-form hypothesis. -/
def CanonicalEnds (s : Config n Label SortName) :=
  ∀ {i a}, s.endpoint i = some a → Scoped.Local.Exposes a .end → a = .end

def Always (R : Fin n → Prop) (P : Config n Label SortName → Prop) (s : Config n Label SortName) :=
  ∀ {trace t}, Run (Step R) trace s t → P t

namespace Refines

theorem complete (h : Refines s x) (normal : CanonicalEnds s) (done : Complete x) :
    Complete s := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    rw [h.queues, done.1 c]
    exact ⟨h.stopped, h.dead⟩
  · intro r
    rcases done.2.1 r with stopped | ended
    · exact .inl (h.stopped stopped)
    obtain ⟨_, eq, sub⟩ := h.actual ended
    exact .inr (eq.trans (congrArg some (normal eq (sub.ended .end))))
  · rw [h.queues]
    exact done.2.2

theorem deadlockFree (h : Refines s x) (free : DeadlockFree R x)
    (valid : Always R DataOutputs x) (normal : Always R CanonicalEnds s) :
    DeadlockFree R s := by
  refine ⟨h.safe free.1, ?_⟩
  intro trace t run stuck
  obtain ⟨_, path, sub⟩ := h.runs free.1 run
  apply sub.complete (normal run)
  apply free.2 path
  intro e can
  obtain ⟨_, _, enabled⟩ := sub.reflect (valid path) can
  exact stuck _ enabled

/-- Each state in the lifted path records the exact reference prefix reaching it. -/
private structure Witness (p : Path R Label SortName) (x : Config n Label SortName) (i : Nat) where
  state : Config n Label SortName
  related : Refines (p.state i) state
  reached : ∃ trace, Run (Step R) trace x state

private theorem advance_path (p : Path R Label SortName) (safe : Safe R x)
    (i : Nat) (w : Witness p x i) :
    ∃ v : Witness p x (i+1), match p.event i with
      | none => v.state = w.state
      | some e => Step R e w.state v.state := by
  have follows := p.follows i
  cases eq : p.event i <;> rw [eq] at follows
  · exact ⟨⟨w.state, follows.1.symm ▸ w.related, w.reached⟩, rfl⟩
  · obtain ⟨_, run⟩ := w.reached
    obtain ⟨_, move, sub⟩ := w.related.simulate (safe_property.after_run safe run) follows.1
    exact ⟨⟨_, sub, _, run.append (.cons move .empty)⟩, move⟩

theorem lift_path (p : Path R Label SortName) (h : Refines (p.state 0) x)
    (safe : Safe R x) (valid : Always R DataOutputs x) (fair : p.Fair) :
    ∃ q : Path R Label SortName, q.state 0 = x ∧ q.event = p.event ∧ q.Fair ∧
      ∀ i, Refines (p.state i) (q.state i) := by
  let w : ∀ i, Witness p x i := Nat.rec ⟨x, h, _, .empty⟩
    (fun i prev => Classical.choose (advance_path p safe i prev))
  have moves (i : Nat) : match p.event i with
      | none => (w (i+1)).state = (w i).state
      | some e => Step R e (w i).state (w (i+1)).state :=
    Classical.choose_spec (advance_path p safe i (w i))
  let q : Path R Label SortName := {
    state := fun i => (w i).state
    event := p.event
    follows := by
      intro i
      have step := moves i
      have old := p.follows i
      cases eq : p.event i <;> rw [eq] at step old <;> exact ⟨step, old.2⟩ }
  have reflectAt (i : Nat) {e} (can : Enabled R (q.state i) e) :
      ∃ d, Network.Matches e d ∧ Enabled R (p.state i) d := by
    obtain ⟨_, run⟩ := (w i).reached
    exact (w i).related.reflect (valid run) can
  refine ⟨q, rfl, rfl, ?_, fun i => (w i).related⟩
  constructor
  · intro i c m can
    obtain ⟨d, eq, enabled⟩ := reflectAt i can
    cases d <;> simp [Network.Matches] at eq
    subst_vars
    exact fair.send i _ _ enabled
  · intro i c m can
    obtain ⟨d, eq, enabled⟩ := reflectAt i can
    change Action.recv c m = d at eq
    subst d
    exact fair.recv i c m enabled
  · intro i c can
    obtain ⟨d, eq, enabled⟩ := reflectAt i can
    change Action.detect c = d at eq
    subst d
    exact fair.detect i c enabled

theorem live_transfer (h : Refines s x) (live : Live R x)
    (valid : Always R DataOutputs x) : Live R s := by
  refine ⟨h.safe live.1, ?_⟩
  intro trace t run p start fair
  obtain ⟨y, path, sub⟩ := h.runs live.1 run
  have suffix : Always R DataOutputs y := fun rest => valid (path.append rest)
  have atStart : Refines (p.state 0) y := start.symm ▸ sub
  obtain ⟨q, first, events, fair', rel⟩ :=
    lift_path p atStart (safe_property.after_run live.1 path) suffix fair
  have good := live.2 path q first fair'
  constructor
  · intro i c m rest head
    rw [(rel i).queues] at head
    obtain ⟨j, le, event⟩ := good.drain i c m rest head
    exact ⟨j, le, by rw [← events, event]⟩
  · intro i c waiting
    rcases good.respond i c ((rel i).waiting waiting) with ⟨m, j, le, event⟩ | ⟨j, le, event⟩
    · exact .inl ⟨m, j, le, by rw [← events, event]⟩
    · exact .inr ⟨j, le, by rw [← events, event]⟩

end Refines

/-- The exact configuration supplies progress and liveness, and the implementation
    is free to narrow internal choices. No global step theorem is assumed here. -/
theorem Protocol.Associated.transfer [DecidableEq Label] [DecidableEq SortName]
    {f : Protocol.Failed n} {g : Protocol.Runtime n Label SortName 0}
    (assoc : Protocol.Associated f g s) (normal : Always R CanonicalEnds s)
    (base : ∀ x, Protocol.Exact f g x →
      Always R DataOutputs x ∧ DeadlockFree R x ∧ Live R x) :
    Safe R s ∧ DeadlockFree R s ∧ Live R s := by
  obtain ⟨_, exactProj, sub⟩ := assoc
  obtain ⟨valid, free, live⟩ := base _ exactProj
  exact ⟨sub.safe free.1, sub.deadlockFree free valid normal, sub.live_transfer live valid⟩

end Mpst.CrashStop.Async
