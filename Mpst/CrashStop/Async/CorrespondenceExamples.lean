import Mpst.CrashStop.Async.HeadProgress
import Mpst.CrashStop.Async.CommittedExamples
import Mpst.CrashStop.Async.SilentLoop

namespace Mpst.CrashStop.Async.Protocol.Committed

namespace Silent

private def readBody : Scoped.Local (Fin 3) (Option Bool) Unit 1 :=
  .branch (.receive, 0) (some true) [] (.var 0) (.cons none [] (.var 0) .nil)

theorem running_head : ProductiveHead up running := by
  apply ProductiveHead.loop
  · constructor
    · intro r _ a eq
      have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases cases3 with rfl | rfl | rfl
      · change some output = some a at eq
        cases eq
        let body : Scoped.Local (Fin 3) (Option Bool) Unit 1 :=
          .branch (.send, 1) (some true) [] (.var 0) .nil
        exact ⟨Scoped.Term.unfold body, rfl, .inr (implements_unfold (body := body) rfl rfl)⟩
      · change some input = some a at eq
        cases eq
        exact ⟨Scoped.Term.unfold readBody, rfl, .inr (implements_unfold (body := readBody) rfl rfl)⟩
      · change some (.end : Local 3 Bool Unit) = some a at eq
        cases eq
        exact ⟨.end, rfl, .inl rfl⟩
    · intro q empty
      exact .ready (empty _) (.cons (.loop empty) (.cons (.loop empty) .nil))
  · apply ProductiveHead.ready rfl
    intro r _ ne
    change r ≠ 1 at ne
    have two : r = 0 ∨ r = 2 := by omega
    rcases two with rfl | rfl <;> rfl

theorem failed_head : ProductiveHead down failed := by
  apply ProductiveHead.loop
  · constructor
    · intro r live a eq
      have cases3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases cases3 with rfl | rfl | rfl
      · cases live
      · change some input = some a at eq
        cases eq
        exact ⟨Scoped.Term.unfold readBody, rfl, .inr (implements_unfold (body := readBody) rfl rfl)⟩
      · change some (.end : Local 3 Bool Unit) = some a at eq
        cases eq
        exact ⟨.end, rfl, .inl rfl⟩
    · intro q empty
      exact .detect (.there .here) (empty _ rfl) (.loop empty)
  · exact .pending (fun _ _ => rfl) rfl

theorem failed_progress {s : S} (ok : Associated down failed s) :
    ∃ e h t, Ordinary e ∧ Reduces reliable down e failed h ∧ Step reliable e s t ∧
      Associated down h t :=
  common_step reliable failed_head ok


/-- The continuation of Hello is recursive. B is idle at the first send. -/
theorem hello_associated :
    ∃ h t, Reduces reliable up hello (Scoped.Async.initial source) h ∧
      Step reliable hello initial t ∧ Associated up h t := by
  have ex : Exact up (Scoped.Async.initial source) initial := by
    constructor
    · intro r; simp [initial, up]
    · intro r _
      rw [initial_eq]
      exact checked r
    · intro d; simp [initial]
    · exact .ready (fun _ => rfl) (.cons (.loop (fun _ _ => rfl)) .nil)
  have plain : PlainAway up ca.receiver (Scoped.Async.initial source) := by
    intro i _ ne
    change i ≠ 0 at ne
    have cases3 : i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl <;> rfl
  cases prefix_local with
  | cons step _ =>
    obtain ⟨_, move, ok⟩ := sender_forward ex.associated plain step
    exact ⟨_, _, move, step, ok⟩

end Silent

section
open Pending

/-- Recover the association at both intermediate states from the initial
    association and the steps, without computing either residual projection. -/
theorem drain_associated :
    Associated (mark up 0) recovery received ∧
    Associated (mark up 0) .end (received.advance 1 .end) := by
  obtain ⟨a, b, c, d⟩ := drain_first
  obtain ⟨_, _, _, first, _, _⟩ := receiver_correspondence trusted
    sender_failure.2.2.associated (fun _ _ => rfl) rfl
  obtain ⟨-, hg⟩ := first.globalOnly a (by intro r eq; cases eq) rfl
  obtain ⟨-, ht⟩ := first.localOnly b (by intro r eq; cases eq) rfl
  have mid := first.residual
  rw [← hg, ← ht] at mid
  obtain ⟨_, _, _, last, _, _⟩ := receiver_correspondence trusted mid (fun _ _ => rfl) rfl
  obtain ⟨-, hg⟩ := last.globalOnly c (by intro r eq; cases eq) rfl
  obtain ⟨-, ht⟩ := last.localOnly d (by intro r eq; cases eq) rfl
  exact ⟨mid, hg.symm ▸ ht.symm ▸ last.residual⟩

theorem lost_associated :
    ∃ m h t, Reduces trusted (mark up 1) (.send link m) second h ∧
      Step trusted (.send link m) (middle.fail 1) t ∧ Associated (mark up 1) h t := by
  have ex : Exact (mark up 1) second (middle.fail 1) := by
    constructor
    · intro r
      have two : r = 0 ∨ r = 1 := by omega
      rcases two with rfl | rfl <;> decide
    · intro r live
      have two : r = 0 ∨ r = 1 := by omega
      rcases two with rfl | rfl
      · rfl
      · cases live
    · exact (Step.crash (R := fun _ => False) (r := 1) id
        (show middle.endpoint 1 = some inp from rfl) (by intro e; cases e)).available two_sends.1.available
    · have empty : EmptyLive (mark up 1) (middle.fail 1).queue := by
        intro d live
        simp [mark, replaceAt, up] at live
        have ne : d ≠ link := by intro eq; subst d; exact live rfl
        simp [Config.fail, middle, ne, live]
      exact .ready (by intro e; cases e) (.cons (.done empty) (.cons (.done empty) .nil))
  apply sender_progress trusted ex.associated rfl
  intro r _ ne
  have eq : r = 0 := by change r ≠ 1 at ne; omega
  subst r
  rfl

end
end Mpst.CrashStop.Async.Protocol.Committed
