import Mpst.CrashStop.Async.Process.Fairness
import Mpst.CrashStop.Async.Safety.Guarantees

namespace Mpst.CrashStop.Async.Network

variable {n : Nat} {L S : Type} {V : S → Type} {R : Fin n → Prop}
  {s t : Network n L V} {x : Config n L S} {c : Cfsm.Channel n}

/-- Consume this particular value, preserving the original tail and any
    messages concurrently appended on the same FIFO. -/
def Drains (R : Fin n → Prop) (s : Network n L V) (c : Cfsm.Channel n)
    (m : Process.Message L V) (rest : List (Process.Message L V)) : Prop :=
  ∃ trace u v more, Run (Reduces R) trace s u ∧
    u.queue c = some (m :: (rest ++ more)) ∧ Reduces R (.recv c m.erase) u v ∧
    v.queue c = some (rest ++ more)

/-- The original input takes a branch with the actual payload or the
    distinguished recovery signal. -/
def Answers (R : Fin n → Prop) (s : Network n L V) (c : Cfsm.Channel n)
    (a : Program n L V) : Prop :=
  ∃ trace u v b, Run (Reduces R) trace s u ∧ u.program c.receiver = some a ∧
    v.program c.receiver = some b ∧
    ((∃ m, Process.Step c.sender (tag m) .receive a b ∧ Reduces R (.recv c m.erase) u v) ∨
      (Process.Step c.sender signal .receive a b ∧ Reduces R (.detect c) u v))

/-- Definition 5.6 for point-to-point FIFOs. The universal prefix includes crashes. -/
def SessionLive (R : Fin n → Prop) (s : Network n L V) : Prop :=
  ∀ ⦃trace t⦄, Run (Reduces R) trace s t →
    (∀ c m rest, t.queue c = some (m :: rest) → Drains R t c m rest) ∧
    (∀ (c : Cfsm.Channel n) a b offered, t.program c.receiver = some a →
      Process.Step c.sender offered .receive a b → Answers R t c a)

variable (p : Execution n L V)

/-- Track an obligation up to its first discharge. A later occurrence may
    have the same erased label but a different value or continuation. -/
private theorem until_event (R : Fin n → Prop) (I : Network n L V → Prop)
    (goal : Prop) (P : Action n L S → Prop) (initial : I (p.states 0))
    (event : ∃ i e, p.events i = some e ∧ P (action e))
    (progress : ∀ {trace u v e}, Run (Reduces R) trace (p.states 0) u → I u →
      Scheduled e u v → goal ∨ (I v ∧ ¬ P (action e))) : goal := by
  apply Classical.byContradiction
  intro no
  have inv (i : Nat) : ∃ trace, Run (Reduces R) trace (p.states 0) (p.states i) ∧ I (p.states i) := by
    induction i with
    | zero => exact ⟨_,.empty,initial⟩
    | succ i ih =>
      obtain ⟨_,run,ok⟩ := ih
      have h := p.follows i
      cases eq : p.events i <;> simp only [eq,Cfsm.ExecutionStep] at h
      · rw [h.1]; exact ⟨_,run,ok⟩
      · exact ⟨_,run.append (.cons h.reduces .empty),((progress run ok h).resolve_left no).1⟩
  obtain ⟨i,e,eq,yes⟩ := event
  obtain ⟨_,run,ok⟩ := inv i
  have h := p.follows i
  simp only [eq,Cfsm.ExecutionStep] at h
  exact ((progress run ok h).resolve_left no).2 yes

variable {p} {q : Path R L S}

private theorem occurs (map : q.event = fun i => (p.events i).map action)
    {a} (event : q.Eventually 0 a) : ∃ i e, p.events i = some e ∧ action e = a := by
  obtain ⟨i,_,eq⟩ := event
  rw [map] at eq
  obtain ⟨e,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨i,e,h,rfl⟩

private theorem drain {m rest} (head : (p.states 0).queue c = some (m :: rest))
    (ev : ∃ i e, p.events i = some e ∧ action e = .recv c m.erase) :
    Drains R (p.states 0) c m rest := by
  apply until_event p R (fun u => ∃ more, u.queue c = some (m :: (rest ++ more))) _
    (· = .recv c m.erase) ⟨[],by simpa using head⟩ ev
  rintro trace u v e run ⟨more,front⟩ step
  by_cases same : e = ⟨.receive,c,some m⟩
  · subst e
    left
    cases step with
    | recv on eq inp =>
      cases (List.cons.inj (Option.some.inj (front.symm.trans eq))).2
      exact ⟨_,_,_,more,run,front,.recv on front inp,by simp [write,replaceAt]⟩
  obtain ⟨extra,h⟩ := step.head front same
  right
  refine ⟨⟨more ++ extra,by simpa [List.append_assoc] using h⟩,?_⟩
  cases step <;> simp [action] <;> grind

private theorem answer {a b offered}
    (on : (p.states 0).program c.receiver = some a)
    (inp : Process.Step c.sender offered .receive a b)
    (map : q.event = fun i => (p.events i).map action)
    (ev : (∃ m, q.Eventually 0 (.recv c m)) ∨ q.Eventually 0 (.detect c)) :
    Answers R (p.states 0) c a := by
  apply until_event p R (fun u => u.program c.receiver = some a) _
    (fun e => (∃ m, e = .recv c m) ∨ e = .detect c) on
  · rcases ev with ⟨m,h⟩ | h
    · obtain ⟨i,e,eq,act⟩ := occurs map h
      exact ⟨i,e,eq,.inl ⟨m,act⟩⟩
    · obtain ⟨i,e,eq,act⟩ := occurs map h
      exact ⟨i,e,eq,.inr act⟩
  intro trace u v e run live step
  by_cases idle : c.receiver ≠ e.subject
  · right
    refine ⟨(step.idle idle).trans live,?_⟩
    cases step <;> simp [action] <;> grind [Cfsm.Event.subject]
  left
  have who : c.receiver = e.subject := Classical.byContradiction idle
  cases step with
  | send active out =>
    rw [who] at live
    cases Option.some.inj (live.symm.trans active)
    cases (inp.direction_peer out).1
  | @recv _ d _ _ _ _ active head read | @detect _ d _ _ dead active empty read =>
    change c.receiver = d.receiver at who
    rw [who] at live
    cases Option.some.inj (live.symm.trans active)
    have same : c = d := by
      have src := (inp.direction_peer read).2
      cases c; cases d; simp_all only
    subst d
    first
    | exact ⟨_,_,_,_,run,active,by simp [write,advance,replaceAt],
        .inl ⟨_,read,.recv active head read⟩⟩
    | exact ⟨_,_,_,_,run,active,by simp [advance,replaceAt],
        .inr ⟨read,.detect dead active empty read⟩⟩

/-- Theorem 5.7, parametrised by the configuration guarantees. -/
theorem session_liveness (typed : Typed s x) (live : Live R x)
    (valid : Always R DataOutputs x) : SessionLive R s := by
  intro trace t run
  obtain ⟨p,rfl,fair⟩ := exists_fair t
  obtain ⟨q,map,ok,h⟩ := live_suffix p typed live valid run fair
  constructor
  · intro c m rest head
    have front := h.queues c
    rw [head] at front
    exact drain head (occurs map (ok.drain 0 c m.erase (rest.map Process.Message.erase) front))
  · intro c a b offered on inp
    obtain ⟨_,eq,impl⟩ := h.live on
    obtain ⟨_,read,_⟩ := inp.preservation impl
    exact answer on inp map (ok.respond 0 c ⟨_,_,_,_,eq,read⟩)

end Mpst.CrashStop.Async.Network

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {L S : Type} [DecidableEq L] [DecidableEq S] {V : S → Type}
  {R : Fin n → Prop} {s : Network n L V} {x : Config n L S}
  {reliable : Fin n → Bool} {source : Global n L S 0}

theorem Realized.session_liveness (ok : Realized R x) (typed : Network.Typed s x) :
    Network.SessionLive R s :=
  Network.session_liveness typed ok.live ok.outputs

theorem Checked.session_liveness (ok : Checked reliable source)
    (typed : Network.Typed s (initialConfig reliable source)) :
    Network.SessionLive (fun i => reliable i) s :=
  ok.realized.session_liveness typed

theorem Checked.refined_session_liveness (ok : Checked reliable source)
    (sub : Refines x (initialConfig reliable source)) (typed : Network.Typed s x) :
    Network.SessionLive (fun i => reliable i) s := by
  apply Network.session_liveness typed (ok.refinement sub).2.1
  intro trace y run
  obtain ⟨_,path,after⟩ := sub.runs ok.realized.safe run
  exact after.outputs (ok.realized.outputs path)

end Mpst.CrashStop.Async.Protocol.Committed
