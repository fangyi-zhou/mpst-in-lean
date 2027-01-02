import Mpst.Connection.Core.Projection

namespace Mpst.Connection.BinderPolicy

variable {n d : Nat} {L : Type} {p : Port n L} {v : Local n L 0}

@[simp] theorem close_self :
    preserve.close (.var 0 : Local n L (d+1)) = .end := rfl

@[simp] theorem close_outer (i : Fin d) :
    preserve.close (.var i.succ : Local n L (d+1)) = .var i := by
  simp [close]

private theorem unfold_step {body : Local n L 1} :
    LocalStep p (.mu body) v ↔ LocalStep p body.unfold v :=
  ⟨by intro h; cases h; assumption, .unfold⟩

private theorem bind_step (t : Local n L (d+1)) (env : Fin d → Local n L 0) :
    let u := (Scoped.Term.mu t).substitute env
    LocalStep p u v ↔ LocalStep p (t.substitute (Fin.cases u env)) v := by
  simp only [Scoped.Term.substitute, unfold_step, Scoped.Term.unfold_liftSubstitution]

/-- Closing a projected binder in any environment has exactly the moves
    of its body with the closed endpoint substituted for the bound variable.
    The same successor is required on both sides. -/
theorem close_step (t : Local n L (d+1)) (env : Fin d → Local n L 0) :
    let u := (preserve.close t).substitute env
    LocalStep p u v ↔ LocalStep p (t.substitute (Fin.cases u env)) v := by
  cases t with
  | «end» => rfl
  | var i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [Scoped.Term.substitute]
  | mu t | branch _ _ _ _ _ =>
    exact bind_step _ env

theorem projected_step {r : Fin n} {flags : Fin d → Bool} {body : Global n L (d+1)}
    {t : Local n L (d+1)} (env : Fin d → Local n L 0)
    (h : Connection.projectAt r (Fin.cases true flags) body = some t) :
    ∃ u, Connection.projectAt r flags (.mu body) = some u ∧
      (LocalStep p (u.substitute env) v ↔
       LocalStep p (t.substitute (Fin.cases (u.substitute env) env)) v) := by
  exact ⟨preserve.close t, by unfold Connection.projectAt at *; simp [projectAt, h], close_step t env⟩

end Mpst.Connection.BinderPolicy
