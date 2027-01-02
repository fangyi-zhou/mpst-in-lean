import Mpst.Connection.Correspondence.Eager

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {L : Type} {S : Fin n → Type}
  {M : System n L S} {s t u : Session L S} {a : Event n L}
  {c : Channel n} {l : L} {r : Fin n}

local notation "one" => some (1 : Nat)

/-- Only capacity-one reachable configurations are quantified over. -/
def Prompt (M : System n L S) :=
  ∀ ⦃s⦄, Reach M one (initial M) s → ∀ (c : Channel n) l xs,
    s.queue c = some (l :: xs) → Ready M s c l

/-- Keep at least one message on each buffered channel. Every removed
    prefix consists of forced receives, never speculative choices. -/
inductive Covered (M : System n L S) : Session L S → Prop where
  | small {s : Session L S} : Reach M one (initial M) s → Covered M s
  | lag {s : Session L S} {c : Channel n} {l : L} {t : Session L S} : Ready M s c l → Step M none (input c l) s t →
      t.queue c ≠ some [] → Covered M t → Covered M s

theorem one_length (path : Reach M one (initial M) s) (c : Channel n) :
    ((s.queue c).getD []).length ≤ 1 := by
  obtain ⟨_, run⟩ := path
  suffices ∀ {v w es}, Run (Step M one) es v w → ((v.queue c).getD []).length ≤ 1 →
      ((w.queue c).getD []).length ≤ 1 from this run (by simp [initial])
  intro v w es p
  induction p with
  | empty => exact id
  | @cons e v m es w head _ ih =>
    intro size
    apply ih
    have h := head.queues c
    match e with
    | .connect .. | .disconnect .. =>
      simp only [QueueRule] at h; split at h <;> simp_all
    | .data ⟨.receive, b, msg⟩ =>
      simp only [QueueRule] at h; split at h
      · obtain ⟨_, before, after⟩ := h
        simp [before] at size; simp [after, size]
      · rwa [h]
    | .data ⟨.send, b, msg⟩ =>
      simp only [QueueRule] at h; split at h
      · obtain ⟨xs, _, room, after⟩ := h
        have := room 1 rfl
        simpa [after] using this
      · rwa [h.1]

theorem send_empty {k : Capacity} {msg} (step : Step M none (.data ⟨.send,c,msg⟩) s t)
    (empty : s.queue c = some []) (pos : k ≠ some 0) :
    Step M k (.data ⟨.send,c,msg⟩) s t := by
  refine ⟨step.controls, fun d => ?_⟩
  have h := step.queues d
  by_cases eq : d = c
  · subst d
    simp [QueueRule, empty, Room] at h ⊢
    exact ⟨fun b hb => Nat.pos_of_ne_zero (by rintro rfl; contradiction), h⟩
  · simpa [QueueRule, eq] using h

private theorem extend {k} (path : Reach M k (initial M) s) (step : Step M k a s t) :
    Reach M k (initial M) t := by
  obtain ⟨_, run⟩ := path
  exact ⟨_, run.append (.cons step .empty)⟩

theorem Prompt.cover_step (pr : Prompt M) (path : Reach M one (initial M) s)
    (step : Step M none a s t) : Covered M t := by
  match a with
  | .connect .. | .disconnect .. | .data ⟨.receive,_,_⟩ =>
    exact .small (extend path ⟨step.controls, step.queues⟩)
  | .data ⟨.send,b,msg⟩ =>
    obtain ⟨_, xs, before, _, after⟩ := step.send
    cases xs with
    | nil => exact .small (extend path (send_empty step before (by decide)))
    | cons x xs =>
      have size := one_length path b
      simp [before] at size
      subst xs
      have ready := pr path b x _ before
      obtain ⟨mid, take⟩ := ready.consume before one
      obtain ⟨ys, q, tail⟩ := take.recv
      simp [before] at q
      subst ys
      have off : ¬ (Event.data ⟨.send,b,msg⟩).Subject b.receiver := by
        simp [Event.Subject, Event.port, Cfsm.Event.subject, b.distinct.symm]
      obtain ⟨v, send, pop, _⟩ := pop_commute take.unbounded tail step off
      have kept : v.queue b ≠ some [] := by
        obtain ⟨_, _, eq, _, out⟩ := send.send
        simp [out]
      exact .lag (ready.transport (step.idle off)) pop kept
        (.small (extend (extend path take) (send_empty send tail (by decide))))

theorem Covered.step (pr : Prompt M) (h : Covered M s) (step : Step M none a s u) :
    Covered M u := by
  induction h generalizing u with
  | small path => exact pr.cover_step path step
  | @lag s c l t ready first kept covered ih =>
    by_cases acts : a.Subject c.receiver
    · rw [ready.forced first step acts]; exact covered
    obtain ⟨xs, _, tail⟩ := first.recv
    obtain ⟨v, next, pop, keep⟩ := pop_commute first tail step acts
    exact .lag (ready.transport (step.idle acts)) pop (keep (by rintro rfl; contradiction)) (ih next)

theorem Prompt.cover (pr : Prompt M) (path : Reach M none (initial M) s) : Covered M s := by
  obtain ⟨_, run⟩ := path
  have base : Covered M (initial M) := .small ⟨_, .empty⟩
  generalize initial M = t at run base
  induction run with
  | empty => exact base
  | cons step _ ih => exact ih (base.step pr step)

theorem Covered.ready (pr : Prompt M) (h : Covered M s) {xs : List L}
    (q : s.queue c = some (l :: xs)) : Ready M s c l := by
  induction h generalizing c l xs with
  | small path => exact pr path c l xs q
  | @lag s b m t ready first kept _ ih =>
    by_cases eq : c = b
    · subst b
      obtain ⟨_, hd, _⟩ := first.recv
      cases (List.cons.inj (Option.some.inj (q.symm.trans hd))).1
      exact ready
    · have same : t.queue c = s.queue c := by simpa [QueueRule, eq] using first.queues c
      have other := ih (same.trans q)
      by_cases h : c.receiver = b.receiver
      · obtain ⟨ys, _, tail⟩ := first.recv
        cases ys with
        | nil => contradiction
        | cons x rest =>
          have both : Ready M t b x := by
            exact ih tail
          have offer := both.accepts
          unfold Offers at offer
          rw [← h] at offer
          obtain ⟨_, bad⟩ := other.only _ offer
          grind [Channel]
      · exact other.transport (first.idle (by simpa)).symm

theorem Covered.drain (pr : Prompt M) (h : Covered M s) (c : Channel n) :
    ∃ t, Without M none c.sender s t ∧ (t.queue c = none ∨ t.queue c = some []) := by
  cases q : s.queue c with
  | none => exact ⟨_, ⟨[], .empty, by simp⟩, .inl q⟩
  | some xs =>
    induction xs generalizing s with
    | nil => exact ⟨_, ⟨[], .empty, by simp⟩, .inr q⟩
    | cons m ms ih =>
      obtain ⟨v, step⟩ := (h.ready pr q).consume q none
      obtain ⟨ys, before, after⟩ := step.recv
      have same := (List.cons.inj (Option.some.inj (q.symm.trans before))).2
      subst ys
      obtain ⟨t, ⟨es, run, idle⟩, drained⟩ := ih (h.step pr step) after
      refine ⟨_, ⟨_, .cons step run, ?_⟩, drained⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact fun he => c.distinct (input_subject.mp he)
      · exact idle _ later

end Mpst.Connection
