import Mpst.Connection.Correspondence.Cover

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {L : Type} {S : Fin n → Type}
  {M : System n L S} {s t u : Session L S} {a : Event n L}
  {c : Channel n} {l : L} {r : Fin n}

local notation "one" => some (1 : Nat)

theorem Covered.no_fault (pr : Prompt M) (safe : Safe M one) (h : Covered M s) :
    ¬ Fault M s := by
  induction h with
  | small path => exact fun bad => safe path (.inl bad)
  | @lag s c l t ready first kept covered ih =>
    have curr := Covered.lag ready first kept covered
    have untouched {b : Channel n} (ne : b.receiver ≠ c.receiver) :
        t.ctrl b.receiver = s.ctrl b.receiver ∧ t.queue b = s.queue b := by
      refine ⟨first.idle (by simpa), ?_⟩
      have diff : b ≠ c := by rintro rfl; contradiction
      simpa [QueueRule, diff] using first.queues b
    intro bad
    cases bad with
    | reception _ _ q missing => exact missing (curr.ready pr q).accepts
    | orphan _ inactive q => exact (curr.ready pr q).active inactive
    | connection b live offered connected =>
      by_cases same : b.receiver = c.receiver
      · rw [same] at offered
        obtain ⟨_, impossible⟩ := ready.only _ offered
        contradiction
      obtain ⟨ctrl, qs⟩ := untouched same
      apply ih
      apply Fault.connection b
      · simpa only [Inactive, Menu, Offers, ctrl] using live
      · simpa only [Offers, ctrl] using offered
      · rwa [qs]
    | disconnect b offered badQ =>
      by_cases same : b.receiver = c.receiver
      · rw [same] at offered
        obtain ⟨_, impossible⟩ := ready.only _ offered
        contradiction
      obtain ⟨ctrl, qs⟩ := untouched same
      exact ih (.disconnect b (by simpa only [Offers, ctrl] using offered) (by rwa [qs]))
    | unconnected b offered badQ =>
      by_cases same : b.receiver = c.receiver
      · rw [same] at offered
        obtain ⟨_, peer⟩ := ready.only _ offered
        obtain ⟨_, before, _⟩ := first.recv
        grind [Channel]
      obtain ⟨ctrl, qs⟩ := untouched same
      exact ih (.unconnected b (by simpa only [Offers, ctrl] using offered) (by rwa [qs]))
    | synchronisation b request menu missing =>
      have sender : b.sender ≠ c.receiver := by
        intro eq; rw [eq] at request
        obtain ⟨_, impossible⟩ := ready.only _ request
        contradiction
      have receiver : b.receiver ≠ c.receiver := by
        obtain ⟨_, offer⟩ := menu.1
        intro eq; rw [eq] at offer
        obtain ⟨_, impossible⟩ := ready.only _ offer
        contradiction
      have tx := first.idle (r := b.sender) (by simpa)
      have rx := (untouched receiver).1
      exact ih (.synchronisation b (by simpa only [Offers, tx] using request)
        (by simpa only [Menu, Offers, rx] using menu) (by simpa only [Offers, rx] using missing))

theorem Covered.progress (pr : Prompt M) (progress : Progress M one) (h : Covered M s) :
    ProgressAt M none s := by
  induction h with
  | small path => exact (progress path).unbounded
  | @lag s c l t ready first kept covered ih =>
    refine ⟨?_, ?_, (Covered.lag ready first kept covered).drain pr⟩
    · intro r active
      by_cases eq : r = c.receiver
      · exact ⟨_, _, _, ⟨_, .empty⟩, input_subject.mpr eq, first⟩
      have same := first.idle (r := r) (by simpa)
      obtain ⟨v, e, u, ⟨es, run⟩, who, step⟩ :=
        ih.role r (by simpa only [Inactive, Menu, Offers, same] using active)
      exact ⟨_, _, _, ⟨_, .cons first run⟩, who, step⟩
    · intro b m request
      have idle : ¬ (input c l).Subject b.sender := by
        intro act
        rw [input_subject.mp act] at request
        obtain ⟨_, impossible⟩ := ready.only _ request
        contradiction
      obtain ⟨v, ⟨es, run, off⟩, accept⟩ :=
        ih.connect b m (by simpa only [Offers, first.idle idle] using request)
      refine ⟨_, ⟨_, .cons first run, ?_⟩, accept⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact idle
      · exact off _ later

/-- Promptness only inspects one-bounded states. It permits a full
    channel with a pending send, including an unbounded stream. -/
theorem Prompt.lift (pr : Prompt M) (safe : Safe M one) (progress : Progress M one) :
    Safe M none ∧ Progress M none := by
  have live : Progress M none := fun _ reach => (pr.cover reach).progress pr progress
  refine ⟨?_, live⟩
  intro s reach err
  rcases err with bad | ⟨stuck, r, active⟩
  · exact (pr.cover reach).no_fault pr safe bad
  · exact active ((live reach).finished stuck r)

end Mpst.Connection
