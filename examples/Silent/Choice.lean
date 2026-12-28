import Mpst.Silent

namespace Mpst.Silent.Choice
open Scoped

abbrev E := Endpoint (Fin 3) Bool Unit

def input (l : Bool) : E := .branch (.act .receive 1) l [] .end .nil
def waiting : E := .branch .sum false [] (input false) (.cons true [] (input true) .nil)

theorem only {l k d p s y} (v : Visible d p k s (input l) y) :
    d = .receive ∧ p = 1 ∧ k = l := by
  obtain ⟨hd, hp, sel⟩ := v.at_act (by unfold input; exact .branch)
  refine ⟨hd, hp, ?_⟩
  cases sel with
  | here => rfl
  | there h => cases h

theorem compatible : Compatible (input false) (input true) := by
  intro _ _ _ _ _ _ _ _ _ _ a b
  obtain ⟨ha, pa, ka⟩ := only a
  obtain ⟨hb, pb, kb⟩ := only b
  exact ⟨ha, hb, pa.trans pb.symm, by simp [ka, kb]⟩

theorem choose (l : Bool) : waiting ⇝ input l := by
  cases l
  · exact .skip .branch .here
  · exact .skip .branch (.there .here)

theorem accepts (l : Bool) : Visible .receive 1 l [] waiting .end :=
  .pre (choose l) (.act .branch .here)

/-- After left, A is done and B must send red (false). -/
def afterLeft (c : E) : Network (Fin 3) Bool Unit :=
  fun r => if r = 0 then .end else if r = 1 then .branch (.act .send 2) false [] .end .nil else c

theorem delayed : Sync ⟨1, 2, by decide, false, []⟩ (afterLeft waiting) (fun _ => .end) := by
  refine ⟨.act .branch .here, accepts false, ?_⟩
  intro r h k
  have : r = 0 := by change r ≠ 1 at h; change r ≠ 2 at k; omega
  subst r
  rfl

/-- If C independently takes the silent branch leading to blue, no communication is possible. -/
theorem eager_stuck {a y} (step : Sync a (afterLeft (input true)) y) : False := by
  have send := step.send
  have recv := step.recv
  have cases3 (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases3 a.sender with h | h | h <;> rw [h] at send
  · exact send.at_end .end
  · change Visible _ _ _ _ (.branch (.act .send 2) false [] .end .nil) _ at send
    obtain ⟨_, eq, sel⟩ := send.at_act .branch
    rw [eq] at recv
    have blue := (only recv).2.2
    generalize a.label = k at sel blue
    generalize a.payloads = s at sel
    generalize y 1 = u at sel
    cases sel with
    | here => contradiction
    | there bad => cases bad
  · cases (only send).1

abbrev G := Protocol (Fin 3) Bool Unit
def ab : Channel (Fin 3) := ⟨0, 1, by decide⟩
def bc : Channel (Fin 3) := ⟨1, 2, by decide⟩
def reply (k : Bool) : G := wrap bc k [] .end
def protocol : G := .branch ab false [] (reply false) (.cons true [] (reply true) .nil)
def output (k : Bool) : E := .branch (.act .send 2) k [] .end .nil
def alice : E := .branch (.act .send 1) false [] .end (.cons true [] .end .nil)
def bob : E := .branch (.act .receive 0) false [] (output false) (.cons true [] (output true) .nil)
def initial : Network (Fin 3) Bool Unit := fun r =>
  if r = 0 then alice else if r = 1 then bob else waiting

theorem pair {P : Rel (Fin 3) Bool Unit} {f : Bool → E} (next : ∀ k, P (reply k) (f k)) :
    Aligned P (.cons false [] (reply false) (.cons true [] (reply true) .nil))
      (.cons false [] (f false) (.cons true [] (f true) .nil)) := by
  refine ⟨by simp [Branches.labels], by simp [Branches.labels], ?_, ?_⟩
  · intro _ _ _ sel
    cases sel with
    | here => exact ⟨_, .here, next false⟩
    | there j =>
      obtain ⟨rfl, rfl, rfl⟩ := singleton j
      exact ⟨_, .there .here, next true⟩
  · intro _ _ _ sel
    cases sel with
    | here => exact ⟨_, .here⟩
    | there j =>
      obtain ⟨rfl, rfl, rfl⟩ := singleton j
      exact ⟨_, .there .here⟩

theorem ended {r : Fin 3} : ¬ Occurs (L := Bool) (S := Unit) r .end := by
  intro o
  cases o with
  | here hd _ | later hd _ _ => cases hd with | branch e => cases e

theorem aliceProjects : Projects 0 protocol alice := by
  let P : Rel (Fin 3) Bool Unit := fun g x =>
    (g = protocol ∧ x = alice) ∨ ∃ k, g = reply k ∧ x = .end
  refine ⟨P, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
  · exact .send (.branch .branch) rfl (.head .branch)
      (pair (f := fun _ => .end) fun i => .inr ⟨i, rfl, rfl⟩)
  · apply ProjectFront.absent _ .end
    intro o
    have hd : Head (reply k) bc (.cons k [] .end .nil) := .branch .branch
    cases o with
    | here e active =>
      obtain ⟨rfl, _⟩ := e.unique hd
      exact active (by unfold Outside; decide)
    | later e pick more =>
      obtain ⟨_, rfl⟩ := e.unique hd
      obtain ⟨_, _, rfl⟩ := singleton pick
      exact ended more

theorem bobProjects : Projects 1 protocol bob := by
  let P : Rel (Fin 3) Bool Unit := fun g x =>
    (g = protocol ∧ x = bob) ∨ (∃ k, g = reply k ∧ x = output k) ∨ (g = .end ∧ x = .end)
  refine ⟨P, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .recv (.branch .branch) rfl (.head .branch)
      (pair (f := output) fun i => .inr (.inl ⟨i, rfl, rfl⟩))
  · exact .send (.branch .branch) rfl (.head .branch) (.one (.inr (.inr ⟨rfl,rfl⟩)))
  · exact .absent ended .end

theorem carolProjects : Projects 2 protocol waiting := by
  let P : Rel (Fin 3) Bool Unit := fun g x =>
    (g = protocol ∧ x = waiting) ∨ (g = .end ∧ x = .end)
  refine ⟨P, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine .skip (.branch .branch) (by unfold Outside; decide) (.head .branch)
      ⟨?_, ?_⟩ (pair (f := input) fun _ => trivial) ?_
    · intro _ _ _ pick
      cases pick with
      | here => exact ⟨_, _, _, _, _, .act .branch .here⟩
      | there j =>
        obtain ⟨_, _, rfl⟩ := singleton j
        exact ⟨_, _, _, _, _, .act .branch .here⟩
    · intro _ _ _ _ _ _ i j ne
      cases i with
      | here =>
        cases j with
        | here => exact (ne rfl).elim
        | there t => obtain ⟨_, _, rfl⟩ := singleton t; exact compatible
      | there t =>
        obtain ⟨rfl, _, rfl⟩ := singleton t
        cases j with
        | here =>
          intro _ _ _ _ _ _ _ _ _ _ a b
          obtain ⟨u,v,w,k⟩ := compatible b a
          exact ⟨v,u,w.symm,Ne.symm k⟩
        | there u => exact (ne (singleton u).1.symm).elim
    · intro _ _ _ _ i j
      cases i with
      | here =>
        cases j with
        | here => exact .recv (.branch .branch) rfl (.head .branch) (.one (.inr ⟨rfl,rfl⟩))
        | there t => cases (singleton t).1
      | there t =>
        obtain ⟨rfl, rfl, rfl⟩ := singleton t
        cases j with
        | there u =>
          obtain ⟨_, _, rfl⟩ := singleton u
          exact .recv (.branch .branch) rfl (.head .branch) (.one (.inr ⟨rfl,rfl⟩))
  · exact .absent ended .end

theorem projected (r : Fin 3) : Projects r protocol (initial r) := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact aliceProjects
  · exact bobProjects
  · exact carolProjects

example : ∃ B, Bisimulation B ∧ B protocol initial := operational_correspondence projected

end Mpst.Silent.Choice
