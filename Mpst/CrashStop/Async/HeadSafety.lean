import Mpst.CrashStop.Async.Correspondence

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Local (observes_step_iff observes_functional Ready)
variable {n : Nat} {Label SortName : Type} {r : Fin n} {R : Fin n → Prop}
  {f : Failed n} {q : Buffers n Label SortName} {g : Runtime n Label SortName 0}
  {a : Local n Label SortName}

/-- The next receive is determined by the FIFO, or by a failure only
    when that FIFO has already drained. -/
inductive Incoming (f : Failed n) (q : Buffers n Label SortName) (c : Cfsm.Channel n) :
    Option Label → List SortName → Prop where
  | data : q c = some ((l, args) :: rest) → Incoming f q c (some l) args
  | signal : f c.sender = true → q c = some [] → Incoming f q c none []

structure HeadSafe (f : Failed n) (q : Buffers n Label SortName) (r : Fin n)
    (a : Local n Label SortName) : Prop where
  output : ∀ {peer args b}, ¬ Scoped.Local.Step .send peer none args a b
  input : ∀ {c : Cfsm.Channel n} {k args}, r = c.receiver → Ready a .receive c.sender →
    Incoming f q c k args → ∃ b, Scoped.Local.Step .receive c.sender k args a b

private theorem HeadSafe.change {q' : Buffers n Label SortName} (safe : HeadSafe f q r a)
    (same : ∀ c : Cfsm.Channel n, r = c.receiver → q' c = q c) : HeadSafe f q' r a := by
  refine ⟨safe.output, ?_⟩
  intro c k args dst ready incoming
  apply safe.input dst ready
  cases incoming with
  | data head => exact .data ((same c dst).symm.trans head)
  | signal dead empty => exact .signal dead ((same c dst).symm.trans empty)

private theorem receive_safe {c : Scoped.Channel (Fin n)} {l sorts first rest}
    (cand : Candidate c.receiver (.branch (.ready c) l sorts first rest) a)
    (accept : ∀ {k args}, Incoming f q (channel c) k args →
      ∃ b, Scoped.Local.Step .receive c.sender k args a b) : HeadSafe f q c.receiver a := by
  cases cand.front with
  | hidden _ dst => exact (dst rfl).elim
  | send eq => exact (c.distinct eq.symm).elim
  | receive _ obs =>
    constructor
    · intro peer args b out
      obtain ⟨_, seen, step⟩ := observes_step_iff.mpr out
      cases observes_functional obs seen
      cases step
    · intro d k args dst ready incoming
      obtain ⟨_, _, _, read⟩ := ready
      obtain ⟨_, seen, step⟩ := observes_step_iff.mpr read
      cases observes_functional obs seen
      have peer : d.sender = c.sender := by
        generalize d.sender = p at step ⊢
        cases step; rfl
      cases same_channel peer dst.symm
      exact accept incoming

variable [DecidableEq Label]

theorem Exposure.safe (exp : Exposure r g) (shape : Shape R f false g) (valid : Valid g)
    (live : f r = false) (aligned : SelectedQueues f q g) (cand : Candidate r g a) : HeadSafe f q r a := by
  induction exp generalizing q with
  | @principal _ _ _ _ c actor =>
    cases aligned with
    | ready empty =>
      rcases actor with rfl | rfl
      · cases cand.front with
        | hidden src => exact (src rfl).elim
        | receive eq => exact (c.distinct eq).elim
        | send _ obs _ _ supported =>
          constructor
          · intro peer args b out
            obtain ⟨_, seen, step⟩ := observes_step_iff.mpr out
            cases observes_functional obs seen
            cases step with
            | choose mem => cases (supported _ mem).1 rfl
          · rintro _ _ _ _ ⟨_, _, _, inp⟩ _
            obtain ⟨_, seen, step⟩ := observes_step_iff.mpr inp
            cases observes_functional obs seen
            cases step
      · apply receive_safe cand
        intro k args incoming
        cases incoming with
        | data head => rw [empty live] at head; cases head
        | signal dead => exact (Bool.noConfusion (shape.1.1.symm.trans dead))
  | hidden src dst _ ih =>
    cases aligned with
    | ready _ all =>
      exact ih .here (shape.child .here) (valid_branch.mp valid).2.1
        (all.atIndex .here) (cand.hidden src dst .here)
  | receiver eq =>
    subst r
    apply receive_safe (candidate_receiver.mp cand)
    intro k args incoming
    cases aligned with
    | data pos head =>
      cases incoming with
      | signal _ empty => rw [empty] at head; cases head
      | data index =>
        rw [index] at head
        cases head
        obtain ⟨_, inp, _⟩ := cand.input pos
        exact ⟨_, inp⟩
    | detect pos empty =>
      cases incoming with
      | data head => rw [empty] at head; cases head
      | signal =>
        obtain ⟨_, inp, _⟩ := cand.input pos
        exact ⟨_, inp⟩
  | selected other pos _ ih =>
    have inner := (candidate_pending other pos).mp cand
    have next {q : Buffers n Label SortName} := ih (q := q) (shape.child pos) ((valid_offer.mp valid).2.selected pos)
    cases aligned with
    | detect pick _ tail =>
      cases (pos.unique pick).2.2
      exact next tail inner
    | data pick _ tail =>
      cases (pos.unique pick).2.2
      refine (next tail inner).change ?_
      intro d dst
      simp [replaceAt]
      intro eq; subst d; exact (other dst).elim
  | loop _ ih =>
    cases aligned with
    | loop empty =>
      exact ih shape.opened.relax valid.opened (shape.opened.empty_queues empty)
        (cand.opened shape valid)

theorem Candidate.safe (cand : Candidate r g a) (shape : Shape R f false g) (valid : Valid g)
    (live : f r = false) (aligned : SelectedQueues f q g) : HeadSafe f q r a := by
  by_cases done : Scoped.Local.Exposes a .end
  · have blocked {dir peer k args b} (act : Scoped.Local.Step dir peer k args a b) : False := by
      obtain ⟨_, exposed, head⟩ := act.exposes
      cases done.unique exposed
      cases head
    exact ⟨fun out => blocked out, fun _ ⟨_, _, _, inp⟩ _ => (blocked inp).elim⟩
  · exact (cand.exposure shape valid done).safe shape valid live aligned cand

end Mpst.CrashStop.Async.Protocol.Committed
