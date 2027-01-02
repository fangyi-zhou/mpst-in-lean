import Mpst.CrashStop.Async.Removal.RemovalImage
import Mpst.CrashStop.Async.Liveness.Activity

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {i r : Fin n}
  {R : Fin n → Prop} {f : Failed n} {g h : Runtime n Label SortName 0}
  {a : Local n Label SortName}

theorem Survives.candidate (pair : Survives i g h) (ok : Candidate i g a) : Candidate i h a := by
  obtain ⟨_, _, ⟨_, v, fg, vg, rfl, _⟩, ⟨_, w, fh, vh, rfl, _⟩, cut⟩ := pair
  obtain ⟨_, seen, compatible⟩ := ok
  have eq : visible i g = some v := by simp [visible, fg, vg]
  cases Option.some.inj (eq.symm.trans seen)
  exact ⟨w, by simp [visible, fh, vh], cut.compatible compatible⟩

variable [DecidableEq Label] [DecidableEq SortName]

theorem retains_removal (shape : Shape R f false g) (valid : Valid g)
    (unreliable : ¬ R r) (removed : remove f r g = some h)
    (live : f i = false) (other : i ≠ r) : Retains i g h := by
  obtain ⟨_, eq, next⟩ := shape.remove_role unreliable
  cases Option.some.inj (removed.symm.trans eq)
  have pair := survives_removal shape valid unreliable live other removed
  exact retains_of_candidates (next.validView (valid.remove_role removed) i)
    (fun _ ok => pair.candidate ok)

theorem crash_ready_valid (shape : Shape R f false g) (valid : Valid g) :
    CrashReady R f g :=
  shape.crashes fun _ _ bad _ _ removed _ live other =>
    retains_removal shape valid bad removed live other

end Mpst.CrashStop.Async.Protocol.Committed
