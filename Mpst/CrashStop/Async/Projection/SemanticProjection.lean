import Mpst.Scoped.Async.Projection.PlainCompatibility
import Mpst.CrashStop.Async.Correspondence.PendingForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {r : Fin n}
  {g h : Runtime n Label SortName 0} {a : Local n Label SortName}

/-- A semantic candidate covers every visible menu of the role-specific
    source. It may offer extra inputs but must agree on output labels. -/
def Candidate (r : Fin n) (g : Runtime n Label SortName 0) (a : Local n Label SortName) :=
  ∃ v, visible r g = some v ∧ Scoped.Async.HalfProjects r (Scoped.Async.initial v) a

variable [DecidableEq Label] [DecidableEq SortName]

def ValidView (r : Fin n) (g : Runtime n Label SortName 0) :=
  ∀ v, visible r g = some v → v.guarded ∧ v.distinctLabels

theorem candidate_of_project (pr : project r g = some a) : Candidate r g a := by
  obtain ⟨_, focusEq, computed⟩ := Option.bind_eq_some_iff.mp pr
  obtain ⟨v, viewEq, result⟩ := Option.bind_eq_some_iff.mp computed
  refine ⟨v, by simp [visible, focusEq, viewEq], ?_⟩
  split at result
  · rename_i _ plain
    split at result
    · cases result; exact (Scoped.Global.projectRecursive_async plain).compatible
    · cases result
  · exact Scoped.Global.projectFull_async result

theorem Candidate.project (ok : Candidate r g a) (valid : ValidView r g) :
    ∃ b, Committed.project r g = some b ∧ Scoped.Local.HalfSubtype a b := by
  obtain ⟨v, seen, compatible⟩ := ok
  obtain ⟨guarded, distinct⟩ := valid v seen
  obtain ⟨_, focusEq, viewEq⟩ := Option.bind_eq_some_iff.mp seen
  cases plain : Scoped.Global.projectRecursive r v with
  | some b =>
    refine ⟨b, ?_, (Scoped.Global.projectRecursive_async plain).greatest compatible⟩
    simp [Committed.project, focusEq, projectAt, viewEq, plain,
      Scoped.Global.projectRecursive_distinctLabels plain]
  | none =>
    obtain ⟨b, full, below⟩ := compatible.projectFull Scoped.Local.observes_functional guarded distinct
    exact ⟨b, by simp [Committed.project, focusEq, projectAt, viewEq, plain, full], below⟩

theorem retains_of_candidates (valid : ValidView r h)
    (preserve : ∀ a, Candidate r g a → Candidate r h a) : Retains r g h := by
  intro a pr
  obtain ⟨_, projected, sub⟩ := (preserve a (candidate_of_project pr)).project valid
  exact ⟨_, projected, .inr sub.sync⟩

end Mpst.CrashStop.Async.Protocol.Committed
