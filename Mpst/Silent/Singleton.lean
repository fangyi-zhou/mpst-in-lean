import Mpst.Silent.Projection

namespace Mpst.Silent
open Scoped

variable {R L S : Type} {P : Rel R L S} {g h : Protocol R L S}
  {r : R} {c : Channel R} {x y : Endpoint R L S} {l : L} {s : List S}

theorem Aligned.one (t : P h y) : Aligned P (.cons l s h .nil) (.cons l s y .nil) := by
  refine ⟨by simp [Branches.labels], by simp [Branches.labels], ?_, ?_⟩
  · intro _ _ _ sel
    obtain ⟨rfl, rfl, rfl⟩ := singleton sel
    exact ⟨_, .here, t⟩
  · intro _ _ _ sel
    obtain ⟨rfl, rfl, _⟩ := singleton sel
    exact ⟨_, .here⟩

theorem ProjectFront.silent (hd : Head g c (.cons l s h .nil)) (out : Outside r c)
    (e : Term.Exposes x (.branch .phi l s y .nil)) (live : Productive y)
    (next : ProjectFront r P h y) : ProjectFront r P g x := by
  refine .skip hd out (.head e) ⟨?_, ?_⟩ (.one trivial) ?_
  · intro _ _ _ sel
    obtain ⟨_, _, rfl⟩ := singleton sel
    exact live
  · intro _ _ _ _ _ _ i j ne
    exact (ne ((singleton i).1.trans (singleton j).1.symm)).elim
  · intro _ _ _ _ i j
    obtain ⟨_, _, rfl⟩ := singleton i
    obtain ⟨_, _, rfl⟩ := singleton j
    exact next

end Mpst.Silent
