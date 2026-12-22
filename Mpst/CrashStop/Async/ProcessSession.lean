import Mpst.CrashStop.Async.ProcessLiveness

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {L S : Type} [DecidableEq L] [DecidableEq S] {V : S → Type}
  {R : Fin n → Prop} {f : Failed n} {g h : Runtime n L S 0}
  {s t : Network n L V} {e : Action n L S}

/-- A single session governed by a committed runtime global type. -/
def Session (R : Fin n → Prop) (f : Failed n) (g : Runtime n L S 0)
    (s : Network n L V) : Prop :=
  Shape R f false g ∧ Valid g ∧ ∃ x, Associated f g x ∧ s.Typed x

theorem Checked.session {reliable : Fin n → Bool} {source : Global n L S 0}
    (ok : Checked reliable source) (typed : s.Typed (initialConfig reliable source)) :
    Session (fun i => reliable i) (fun _ => false) (Scoped.Async.initial source) s :=
  ⟨initial_shape ok.handlers, valid_initial.mpr ⟨ok.guarded,ok.distinct⟩,
    _,ok.exact.associated,typed⟩

/-- Theorem 5.2. Internal evaluation is folded into process actions. -/
theorem Session.subject_reduction (ok : Session R f g s) (step : Network.Reduces R e s t) :
    ∃ h, transition R e (f,g) (after f e,h) ∧ Session R (after f e) h t := by
  obtain ⟨shape,valid,_,assoc,typed⟩ := ok
  obtain ⟨_,move,next⟩ := Network.preservation typed step
  obtain ⟨_,path,related⟩ := (operational_correspondence shape valid assoc).forward move
  exact ⟨_,path,shape.step path.1,valid.step path.1,_,related,next⟩

/-- Theorem 5.3. The common action respects the program's internal choice. -/
theorem Session.fidelity (ok : Session R f g s) (enabled : Reduces R f e g h) :
    ∃ d u t, transition R d (f,g) (after f d,u) ∧
      Network.Reduces R d s t ∧ Session R (after f d) u t := by
  obtain ⟨shape,valid,x,assoc,typed⟩ := ok
  have realized : Realized R x := ⟨_,_,shape,valid,assoc⟩
  obtain ⟨_,_,_,_,_,step,_⟩ := (operational_correspondence shape valid assoc).reverse enabled
  obtain ⟨_,_,_,_,act,_⟩ := Network.fidelity typed (realized.outputs .empty) ⟨_,step⟩
  obtain ⟨_,move,next⟩ := Session.subject_reduction ⟨shape,valid,_,assoc,typed⟩ act
  exact ⟨_,_,_,move,act,next⟩

/-- Theorem 5.5. Every surviving role terminates and has empty incoming
    queues. Exactly the crashed receivers have unavailable queues. -/
theorem Session.deadlock_free (ok : Session R f g s) {trace}
    (run : Run (Network.Reduces R) trace s t) (stuck : ∀ e u, ¬ Network.Reduces R e t u) :
    (∀ r a, t.program r = some a → Process.Terminates a) ∧
    (∀ c, t.queue c = none ↔ t.program c.receiver = none) ∧
    (∀ c, t.queue c = none ∨ t.queue c = some []) := by
  obtain ⟨shape,valid,x,assoc,typed⟩ := ok
  obtain ⟨y,path,impl⟩ := Network.subject_reduction typed run
  have endState : Realized R y := realized_safety.after_run ⟨_,_,shape,valid,assoc⟩ path
  obtain ⟨available,ends,queues⟩ := endState.quiescent (by
    intro d can
    obtain ⟨_,_,_,_,act,_⟩ := Network.fidelity impl (endState.outputs .empty) can
    exact stuck _ _ act)
  refine ⟨?_,?_,?_⟩
  · intro r a on
    obtain ⟨_,eq,pr⟩ := impl.live on
    exact pr.terminates (ends _ _ eq)
  · intro c
    have av := available c
    rw [impl.queues] at av
    simp [Network.eraseQueue] at av
    rw [av]
    constructor
    · intro dead
      cases on : t.program c.receiver with
      | none => rfl
      | some a =>
        obtain ⟨_,live,_⟩ := impl.live on
        rw [dead] at live; cases live
    · exact impl.stopped
  · intro c
    have done := queues c
    rw [impl.queues] at done
    cases eq : t.queue c with
    | none => exact .inl rfl
    | some ms => rw [eq] at done; simpa [Network.eraseQueue] using done

theorem Session.live (ok : Session R f g s) : Network.SessionLive R s := by
  obtain ⟨shape,valid,x,assoc,typed⟩ := ok
  have realized : Realized R x := ⟨_,_,shape,valid,assoc⟩
  exact realized.session_liveness typed

end Mpst.CrashStop.Async.Protocol.Committed
