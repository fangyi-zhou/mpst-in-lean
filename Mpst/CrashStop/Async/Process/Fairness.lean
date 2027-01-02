import Mpst.CrashStop.Async.Process.Schedule
import Mpst.CrashStop.Async.Safety.Transfer

namespace Mpst.CrashStop.Async.Network

variable {n : Nat} {L S : Type} {V : S → Type} {R : Fin n → Prop}
  {s t : Network n L V} {x : Config n L S}

abbrev Execution (n : Nat) (L : Type) {S : Type} (V : S → Type) :=
  Cfsm.Execution (Scheduled (n := n) (L := L) (V := V))

theorem exists_fair (s : Network n L V) :
    ∃ p : Execution n L V, p.states 0 = s ∧ p.Fair :=
  Cfsm.exists_fair persistent unique s

variable (p : Execution n L V)

private structure Witness (R : Fin n → Prop) (x : Config n L S) (i : Nat) where
  state : Config n L S
  typed : Typed (p.states i) state
  reached : ∃ trace, Run (Step R) trace x state

private theorem advance_path (i : Nat) (w : Witness p R x i) :
    ∃ v : Witness p R x (i+1), match p.events i with
      | none => v.state = w.state
      | some e => Step R (action e) w.state v.state := by
  have h := p.follows i
  cases eq : p.events i <;> simp only [eq,Cfsm.ExecutionStep] at h
  · exact ⟨⟨_, h.1.symm ▸ w.typed, w.reached⟩, rfl⟩
  · obtain ⟨_, run⟩ := w.reached
    obtain ⟨_, step, typed⟩ := preservation w.typed (h.reduces (R := R))
    exact ⟨⟨_, typed, _, run.append (.cons step .empty)⟩, step⟩

private theorem silent {i} (eq : p.events i = none) : p.events (i+1) = none := by
  have h := p.follows i
  simp only [eq,Cfsm.ExecutionStep] at h
  have k := p.follows (i+1)
  cases e : p.events (i+1) with
  | none => rfl
  | some a =>
    simp only [e,Cfsm.ExecutionStep,h.1] at k
    exact (h.2 _ _ k).elim

theorem lift_fair (typed : Typed (p.states 0) x) (valid : Always R DataOutputs x)
    (fair : p.Fair) :
    ∃ q : Path R L S, q.state 0 = x ∧ q.event = (fun i => (p.events i).map action) ∧
      q.Fair ∧ ∀ i, Typed (p.states i) (q.state i) := by
  let w : ∀ i, Witness p R x i := Nat.rec ⟨x,typed,_,.empty⟩
    (fun i prev => Classical.choose (advance_path p i prev))
  let q : Path R L S := {
    state := fun i => (w i).state
    event := fun i => (p.events i).map action
    follows := by
      intro i
      have h : match p.events i with
          | none => (w (i+1)).state = (w i).state
          | some e => Step R (action e) (w i).state (w (i+1)).state :=
        Classical.choose_spec (advance_path p i (w i))
      cases eq : p.events i <;> rw [eq] at h
      · exact ⟨h,by simp [silent p eq]⟩
      · refine ⟨h,?_⟩
        intro r
        unfold action
        split <;> try split
        all_goals simp }
  -- Receives and detections are both inputs, so fairness fixes the entire event.
  have serveInput (i : Nat) {c : Cfsm.Channel n} {m : Option (Process.Message L V)}
      {u : Network n L V} (ready : Scheduled ⟨.receive, c, m⟩ (p.states i) u) :
      q.Eventually i (action (V := V) ⟨.receive, c, m⟩) := by
    obtain ⟨j, le, ⟨d, ch, msg⟩, ev, dir, same, k⟩ := fair i _ _ ready
    have val := k rfl
    simp only at dir same val
    subst_vars
    exact ⟨j, le, by simp [q, ev]⟩
  refine ⟨q,rfl,rfl,?_,fun i => (w i).typed⟩
  constructor
  · intro i c m can
    obtain ⟨_,run⟩ := (w i).reached
    obtain ⟨_,_,step⟩ := send_fidelity (w i).typed (valid run) can
    generalize eq : p.states i = s at step
    cases step with
    | @send _ _ _ _ k on out =>
      rw [← eq] at on
      obtain ⟨j,le,⟨d,ch,msg⟩,ev,dir,same,_⟩ := fair i _ _ (Scheduled.send on out)
      change d = .send at dir
      change ch = c at same
      subst d ch
      have h := p.follows j
      simp only [ev,Cfsm.ExecutionStep] at h
      cases msg with
      | none => cases h
      | some a => exact ⟨a.erase,j,le,by simp [q,ev,action]⟩
  · intro i c m can
    obtain ⟨_,step⟩ := receive_fidelity (w i).typed can
    generalize eq : p.states i = s at step
    cases step with
    | recv on head inp =>
      rw [← eq] at on head
      exact serveInput i (Scheduled.recv on head inp)
  · intro i c can
    obtain ⟨_,step⟩ := detection_fidelity (w i).typed can
    generalize eq : p.states i = s at step
    cases step with
    | detect off on empty inp =>
      rw [← eq] at off on empty
      exact serveInput i (Scheduled.detect off on empty inp)

/-- The prefix may include arbitrary permitted crashes. For every fair
    concrete suffix, its erased events witness a live configuration path. -/
theorem live_suffix (typed : Typed s x) (live : Live R x) (valid : Always R DataOutputs x)
    {trace} (run : Run (Reduces R) trace s (p.states 0)) (fair : p.Fair) :
    ∃ q : Path R L S, q.event = (fun i => (p.events i).map action) ∧
      q.Live ∧ Typed (p.states 0) (q.state 0) := by
  obtain ⟨y,path,ht⟩ := subject_reduction typed run
  have outputs : Always R DataOutputs y := fun after => valid (path.append after)
  obtain ⟨q,start,eq,f,types⟩ := lift_fair p ht outputs fair
  exact ⟨q,eq,live.2 path q start f,types 0⟩

end Mpst.CrashStop.Async.Network
