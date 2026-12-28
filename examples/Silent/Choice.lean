import Mpst.Silent

namespace Mpst.Silent.Choice
open Scoped

abbrev E := Endpoint (Fin 3) Bool Unit

def input (l : Bool) : E := .branch (.act .receive 1) l [] .end .nil
def waiting : E := .branch .phi false [] (input false) (.cons true [] (input true) .nil)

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

theorem choose (l : Bool) : Tau waiting (input l) := by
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

/-- If C independently takes the blue τ, no communication is possible. -/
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

end Mpst.Silent.Choice
