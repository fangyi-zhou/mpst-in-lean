import Mpst.CrashStop.Async.Journal.Merge
import Mpst.CrashStop.Async.Core.Subtyping

namespace Mpst.CrashStop.Async.Journal
open Scoped.Local
variable {n : Nat} {L S : Type} {s t : Local n L S}

/-- Check every reachable menu, including continuations skipped by width subtyping. -/
abbrev WellFormed (s : Local n L S) := Observe.Validated sees s

/-- LMCS Lemma 4.5, with transitivity in JournalMerge. -/
theorem Sub.refl (ok : WellFormed s) : Sub s s := by
  obtain ⟨inv,start,step⟩ := ok
  apply Sub.coinduct (fun x y => x = y ∧ inv x) ?_ s s ⟨rfl,start⟩
  rintro x _ ⟨rfl,h⟩
  obtain ⟨_,seen,_,next⟩ := step _ h
  exact ⟨_,_,seen,seen,Iff.rfl,.refl fun i hi => ⟨rfl,next i hi⟩⟩

theorem WellFormed.unambiguous (ok : WellFormed s) : Unambiguous s := by
  obtain ⟨inv,start,step⟩ := ok
  apply Unambiguous.coinduct inv ?_ s start
  intro x h
  obtain ⟨_,seen,labels,next⟩ := step _ h
  refine ⟨fun _ other => observes_functional seen.1 other ▸ labels,?_⟩
  intro dir peer l sorts y move
  obtain ⟨_,other,act⟩ := observes_step_iff.mpr move
  cases observes_functional seen.1 other
  cases act with
  | choose mem => exact next _ mem

theorem Sub.below (sub : Sub s t) (ok : WellFormed s) : Below s t :=
  .base (.inr ⟨sub.structural,WellFormed.unambiguous ok⟩)

variable [DecidableEq L] {ts : List (Local n L S)}

theorem merge_wellFormed (m : Merge ts t) : WellFormed t := by
  refine ⟨fun x => ∃ xs, Merge xs x, ⟨_,m⟩,?_⟩
  rintro x ⟨xs,h⟩
  obtain ⟨_,_,out,_,seen,aligned⟩ := h.heads
  refine ⟨_,seen,seen.2.1,?_⟩
  cases out with
  | «end» => intro i hi; cases hi
  | choice =>
    obtain ⟨_,_,_,_,children⟩ := aligned
    exact fun i hi => ⟨_,(children i hi).2.2⟩

/-- The structural lower bound needs no crash-agreement premise. -/
theorem merge_below (m : Merge ts t) (mem : s ∈ ts) : Below t s := by
  refine .base (.inr ⟨?_,WellFormed.unambiguous (merge_wellFormed m)⟩)
  apply SyncSub.coinduct observes observes (SyncSub sees sees) ?_ t s (m.lower mem).sync
  intro x y rel
  obtain ⟨_,_,l,r,step⟩ := rel.heads
  exact ⟨_,_,l.1,r.1,step⟩

end Mpst.CrashStop.Async.Journal
