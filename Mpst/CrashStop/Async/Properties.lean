import Mpst.CrashStop.Async.Association

namespace Mpst.CrashStop.Async.Stream

variable {n : Nat} {Label SortName : Type} {c d : Cfsm.Channel n}
  {g : Global Label SortName} {s t : Config n Label SortName}
  {rest : Data Label SortName} {m : Message Label SortName}

/-- All exact stream projections, including runtime states. -/
def Image (c : Cfsm.Channel n) (s : Config n Label SortName) := ∃ g, Associated c g s

theorem head_enabled (h : Image c s) (head : s.queue d = some (m :: rest)) :
    Enabled (reliable c) s (.recv d m) := by
  obtain ⟨g, eq⟩ := h
  change s = project c g at eq
  subst s
  have same : d = c := by
    apply Classical.byContradiction
    intro ne
    simp [project, ne] at head
  subst d
  rw [fifo, Option.some.injEq] at head
  cases g with
  | running q xs =>
    simp only [pending] at head
    subst q
    exact ⟨_, sound .recv⟩
  | failed q k xs =>
    simp only [pending] at head
    subst q
    exact ⟨_, sound .drain⟩
  | recovered => cases head

theorem waiting_shape (wait : Waiting (project c g) d) : d = c ∧ expected g ≠ [] := by
  obtain ⟨_, _, _, _, live, move⟩ := wait
  obtain ⟨eq, _, ne⟩ := input_shape live move
  exact ⟨eq, ne⟩

theorem image_safe : SafetyProperty (reliable c) (Image (Label := Label) (SortName := SortName) c) where
  head h _ head := head_enabled h head
  recover := by
    rintro _ d ⟨g, eq⟩ wait dead empty
    unfold Associated at eq
    subst_vars
    obtain ⟨rfl, ne⟩ := waiting_shape wait
    rw [sender] at dead
    rw [fifo, Option.some.injEq] at empty
    cases g with
    | running => cases dead
    | recovered => exact (ne rfl).elim
    | failed q k xs =>
      simp only [pending] at empty
      subst q
      exact ⟨_, sound .detect⟩
  unfold := by
    rintro _ r body ⟨g, eq⟩ mu
    unfold Associated at eq
    subst_vars
    simp only [project] at mu
    split at mu
    · cases g with
      | running q xs => cases xs <;> cases mu
      | _ => cases mu
    split at mu
    · cases h : expected g <;> rw [h] at mu <;> cases mu
    · cases mu
  closed := by
    rintro _ e t ⟨g, eq⟩ step
    unfold Associated at eq
    subst_vars
    obtain ⟨_, _, h⟩ := complete step
    exact ⟨_, h⟩

theorem safe : Safe (reliable c) (project c g) := ⟨_, image_safe, g, rfl⟩

private theorem finished (h : expected g = []) : Complete (project c g) := by
  refine ⟨available _ _, ?_, ?_⟩
  · intro i
    cases g with
    | running q xs =>
      simp [expected] at h
      simp [project, source, expected, h, inputs, outputs]
    | failed => simp [expected] at h
    | recovered => simp [project, source, expected, inputs]; grind
  · intro d
    have empty : pending g = [] := by
      cases g <;> simp_all [pending, expected]
    simp [project, empty]
    grind

theorem deadlockFree : DeadlockFree (reliable c) (project c g) := by
  refine ⟨safe, ?_⟩
  intro trace t run stuck
  obtain ⟨u, _, eq⟩ := runs_iff.mp run
  unfold Associated at eq
  subst t
  cases u with
  | recovered => exact finished rfl
  | running q xs =>
    cases q with
    | cons => exact (stuck _ ⟨_, sound .recv⟩).elim
    | nil =>
      cases xs with
      | nil => exact finished rfl
      | cons => exact (stuck _ ⟨_, sound .send⟩).elim
  | failed q k xs =>
    cases q with
    | cons => exact (stuck _ ⟨_, sound .drain⟩).elim
    | nil => exact (stuck _ ⟨_, sound .detect⟩).elim

private theorem after_send (h : Image c s) (step : Step (reliable c) (.send c m) s t) :
    ∃ k rest, t.queue c = some (k :: rest) := by
  obtain ⟨g, eq⟩ := h
  unfold Associated at eq
  subst s
  obtain ⟨u, move, assoc⟩ := complete step
  unfold Associated at assoc
  subst t
  cases move with
  | @send _ q xs =>
    rw [fifo]
    cases q <;> exact ⟨_, _, rfl⟩

/-- F1 forces a send if the receiver is still waiting for unsent data.
F2 then drains the new head. A stopped sender with no data needs F3 instead. -/
theorem live : Live (reliable c) (project c g) := by
  refine ⟨safe, ?_⟩
  intro trace t run p start fair
  have first : Image c (p.state 0) := by
    rw [start]
    exact image_safe.after_run ⟨g, rfl⟩ run
  have all := p.invariant image_safe first
  have drain : ∀ i d m rest, (p.state i).queue d = some (m :: rest) →
      p.Eventually i (.recv d m) :=
    fun i d m _ head => fair.recv i d m (head_enabled (all i) head)
  refine ⟨drain, ?_⟩
  intro i d wait
  obtain ⟨u, eq⟩ := all i
  unfold Associated at eq
  rw [eq] at wait
  obtain ⟨same, ne⟩ := waiting_shape wait
  subst d
  have atHead {m rest} (head : pending u = m :: rest) : p.Eventually i (.recv c m) :=
    drain i c m rest (by rw [eq, fifo, head])
  cases u with
  | recovered => exact (ne rfl).elim
  | failed q k xs =>
    cases q with
    | cons => exact .inl ⟨_, atHead rfl⟩
    | nil => exact .inr (fair.detect i c (by rw [eq]; exact ⟨_, sound .detect⟩))
  | running q xs =>
    cases q with
    | cons => exact .inl ⟨_, atHead rfl⟩
    | nil =>
      cases xs with
      | nil => exact (ne rfl).elim
      | cons m ms =>
        have ready : Enabled (reliable c) (p.state i) (.send c m) := by
          rw [eq]
          exact ⟨_, sound .send⟩
        obtain ⟨_, j, ij, send⟩ := fair.send i c m ready
        have move := p.follows j
        rw [send] at move
        obtain ⟨k, rest, head⟩ := after_send (all j) move.1
        obtain ⟨l, jl, event⟩ := drain (j+1) c k rest head
        exact .inl ⟨k, l, by omega, event⟩

theorem by_projection (c : Cfsm.Channel n) (xs : Data Label SortName) :
    Safe (reliable c) (project c (initial xs)) ∧
    DeadlockFree (reliable c) (project c (initial xs)) ∧
    Live (reliable c) (project c (initial xs)) :=
  ⟨safe, deadlockFree, live⟩

end Mpst.CrashStop.Async.Stream
