import Mpst.CrashStop.Async.Liveness.Responsiveness

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {V : SortName → Type} {R : Fin n → Prop}
  {s t : Network n Label V} {x : Config n Label SortName} {c : Cfsm.Channel n}

/-- A well-formed internal choice never offers the recovery label. -/
def DataOutputs (x : Config n Label SortName) : Prop :=
  ∀ {i a r sorts b}, x.endpoint i = some a → ¬ Scoped.Local.Step .send r none sorts a b

namespace Network

theorem crash_fidelity (h : Typed s x) {r} (can : Enabled R x (.crash r)) :
    Reduces R (.crash r) s (s.fail r) := by
  obtain ⟨_, move⟩ := can
  cases move with
  | crash unreliable live active =>
    obtain ⟨_, eq, typed⟩ := h.program live
    exact .crash unreliable eq (fun done => active (done.exposes_end typed))

/-- Internal choice belongs to the implementation. It may choose another
    offered message on the same channel. -/
theorem send_fidelity (h : Typed s x) (valid : DataOutputs x) {m}
    (can : Enabled R x (.send c m)) :
    ∃ k t, Reduces R (.send c k) s t := by
  obtain ⟨_, move⟩ := can
  cases move with
  | send live out =>
    obtain ⟨_, eq, typed⟩ := h.program live
    obtain ⟨⟨label, sorts, payload⟩, b, sent⟩ := typed.send_ready out
    cases label with
    | none =>
      obtain ⟨_, invalid, _⟩ := sent.preservation typed
      exact (valid live invalid).elim
    | some l =>
      exact ⟨_, _, .send (m := ⟨l, sorts, payload⟩) eq sent⟩

def Matches : Action n Label SortName → Action n Label SortName → Prop
  | .send c _, .send d _ => c = d
  | a, b => a = b

theorem fidelity (h : Typed s x) (valid : DataOutputs x) {e} (can : Enabled R x e) :
    ∃ a t y, Matches e a ∧ Reduces R a s t ∧ Step R a x y ∧ Typed t y := by
  suffices ∃ a t, Matches e a ∧ Reduces R a s t by
    obtain ⟨a, t, same, step⟩ := this
    obtain ⟨y, move, typed⟩ := preservation h step
    exact ⟨a, t, y, same, step, move, typed⟩
  cases e with
  | send c m =>
    obtain ⟨k, t, step⟩ := send_fidelity h valid can
    exact ⟨.send c k, t, rfl, step⟩
  | recv =>
    obtain ⟨t, step⟩ := receive_fidelity h can
    exact ⟨_, t, rfl, step⟩
  | crash => exact ⟨_, _, rfl, crash_fidelity h can⟩
  | detect =>
    obtain ⟨t, step⟩ := detection_fidelity h can
    exact ⟨_, t, rfl, step⟩

theorem Typed.stuck (h : Typed s x) (valid : DataOutputs x)
    (blocked : ∀ e u, ¬ Reduces R e s u) : ∀ e, ¬ Enabled R x e := by
  intro e can
  obtain ⟨_, _, _, _, move, _⟩ := fidelity h valid can
  exact blocked _ _ move

theorem Typed.empty_queues (h : Typed s x)
    (empty : ∀ c, x.queue c = none ∨ x.queue c = some []) :
    ∀ c, s.queue c = none ∨ s.queue c = some [] := by
  intro c
  cases eq : s.queue c with
  | none => exact .inl rfl
  | some ms => simpa [h.queues, eq, eraseQueue] using empty c

theorem deadlock_free (h : Typed s x) (free : DeadlockFree R x)
    (valid : ∀ {events y}, Run (Step R) events x y → DataOutputs y)
    {trace} (run : Run (Reduces R) trace s t) (stuck : ∀ e u, ¬ Reduces R e t u) :
    (∀ r a, t.program r = some a → Process.Terminates a) ∧
      (∀ d, t.queue d = none ∨ t.queue d = some []) := by
  obtain ⟨_, path, typed⟩ := subject_reduction h run
  obtain ⟨_, ends, queues⟩ := free.2 path (typed.stuck (valid path) stuck)
  refine ⟨?_, typed.empty_queues queues⟩
  intro r a live
  obtain ⟨_, eq, impl⟩ := typed.live live
  have ended := (ends r).resolve_left (by simp [eq])
  cases Option.some.inj (eq.symm.trans ended)
  exact impl.terminates .end

end Network
end Mpst.CrashStop.Async
