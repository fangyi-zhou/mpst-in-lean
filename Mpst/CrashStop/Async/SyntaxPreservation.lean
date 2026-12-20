import Mpst.CrashStop.Async.SyntaxRemoval

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Term Branches liftSubstitution liftRenaming)
variable {n d : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {e : Action n Label SortName} {g h : Runtime n Label SortName 0}

mutual
  private theorem rename_flags {d b : Nat} (g : Runtime n Label SortName d)
      (rho : Fin d → Fin b) (flags : Fin b → Bool) :
      (g.rename rho).guardedFrom flags = g.guardedFrom (flags ∘ rho) := by
    cases g with
    | «end» | var => rfl
    | branch _ _ _ a gs =>
      simp only [Term.rename, Term.guardedFrom, rename_flags a, rename_guards gs]; rfl
    | mu body =>
      have eq : Fin.cases false flags ∘ liftRenaming rho = Fin.cases false (flags ∘ rho) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [Term.rename, Term.guardedFrom, rename_flags body, eq]
  private theorem rename_guards {d b : Nat} (gs : Menu n Label SortName d) (rho : Fin d → Fin b) :
      (gs.rename rho).guardedContinuations = gs.guardedContinuations := by
    cases gs with
    | nil => rfl
    | cons _ _ a rest =>
      simp only [Branches.rename, Branches.guardedContinuations, rename_flags a, rename_guards rest]; rfl
end

mutual
  private theorem subst_guards {d b : Nat} (g : Runtime n Label SortName d)
      {σ : Fin d → Runtime n Label SortName b} (safe : ∀ i, (σ i).guarded)
      (flags : Fin b → Bool) :
      (g.substitute σ).guardedFrom flags = g.guardedFrom (fun i => (σ i).guardedFrom flags) := by
    cases g with
    | «end» | var => rfl
    | branch _ _ _ a gs =>
      have eq : (fun i => (σ i).guardedFrom (fun _ => true)) = fun _ => true := funext safe
      simp only [Term.substitute, Term.guardedFrom, subst_guards a safe, eq, subst_menu gs safe]
    | mu body =>
      have lifted : ∀ i, (liftSubstitution σ i).guarded := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          change ((σ j).rename Fin.succ).guardedFrom _ = _
          rw [rename_flags]; exact safe j
      have eq : (fun i => (liftSubstitution σ i).guardedFrom (Fin.cases false flags)) =
          Fin.cases false (fun i => (σ i).guardedFrom flags) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          change ((σ j).rename Fin.succ).guardedFrom (Fin.cases false flags) = _
          rw [rename_flags]; rfl
      simp only [Term.substitute, Term.guardedFrom, subst_guards body lifted, eq]
  private theorem subst_menu {d b : Nat} (gs : Menu n Label SortName d)
      {σ : Fin d → Runtime n Label SortName b} (safe : ∀ i, (σ i).guarded) :
      (gs.substitute σ).guardedContinuations = gs.guardedContinuations := by
    cases gs with
    | nil => rfl
    | cons _ _ a rest =>
      have eq : (fun i => (σ i).guardedFrom (fun _ => true)) = fun _ => true := funext safe
      simp only [Branches.substitute, Branches.guardedContinuations, subst_guards a safe,
        eq, subst_menu rest safe]
end

variable [DecidableEq Label]

theorem Valid.opened {body : Runtime n Label SortName (d+1)} (ok : Valid (.mu body)) :
    Valid body.unfold := by
  refine ⟨?_, Term.distinctLabels_unfold ok.2⟩
  let σ : Fin (d+1) → Runtime n Label SortName d := Fin.cases (.mu body) Term.var
  have safe : ∀ i, (σ i).guarded := by
    intro i
    cases i using Fin.cases with
    | zero => exact ok.1
    | succ => rfl
  change (body.substitute σ).guardedFrom (fun _ => true) = true
  rw [subst_guards body safe, show (fun i => (σ i).guardedFrom (fun _ => true)) = fun _ => true from funext safe]
  exact (valid_mu.mp ok).1.1

mutual
  private theorem initial_checks : ∀ {d : Nat} (g : Global n Label SortName d) (flags : Fin d → Bool),
      (Scoped.Async.initial g).guardedFrom flags = g.guardedFrom flags ∧
      (Scoped.Async.initial g).distinctLabels = g.distinctLabels
    | _, .end, _ | _, .var _, _ => ⟨rfl, rfl⟩
    | _, .mu body, flags => by
      simp only [Scoped.Async.initial, Term.guardedFrom, Term.distinctLabels]
      exact initial_checks body (Fin.cases false flags)
    | _, .branch _ _ _ a gs, _ => by
      obtain ⟨ag, ad⟩ := initial_checks a (fun _ => true)
      obtain ⟨labels, guards, distinct⟩ := initial_menu_checks gs
      simp [Scoped.Async.initial, Term.guardedFrom, Term.distinctLabels, ag, ad, labels, guards, distinct]
  private theorem initial_menu_checks : ∀ {d : Nat} (gs : Choices n Label SortName d),
      (Scoped.Async.initialAlternatives gs).labels = gs.labels ∧
      (Scoped.Async.initialAlternatives gs).guardedContinuations = gs.guardedContinuations ∧
      (Scoped.Async.initialAlternatives gs).distinctAlternatives = gs.distinctAlternatives
    | _, .nil => ⟨rfl, rfl, rfl⟩
    | _, .cons _ _ a rest => by
      obtain ⟨ag, ad⟩ := initial_checks a (fun _ => true)
      obtain ⟨labels, guards, distinct⟩ := initial_menu_checks rest
      simp [Scoped.Async.initialAlternatives, Branches.labels, Branches.guardedContinuations,
        Branches.distinctAlternatives, ag, ad, labels, guards, distinct]
end

theorem valid_initial {a : Global n Label SortName d} :
    Valid (Scoped.Async.initial a) ↔ a.guarded ∧ a.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := initial_checks a (fun _ => true)
  simp only [Valid, Term.guarded, guarded, distinct]

theorem ValidMenu.selected {d : Nat} {gs : Menu n Label SortName d} {k args g j}
    (pos : Scoped.Async.At k args g j gs) (ok : ValidMenu gs) : Valid g := by
  induction pos with
  | here => exact (valid_cons.mp ok).1
  | there _ ih => exact ih (valid_cons.mp ok).2

theorem valid_offer {p l args} {g : Runtime n Label SortName d} {gs} :
    Valid (.branch p l args g gs) ↔
      (Branches.cons l args g gs).labels.Nodup ∧ ValidMenu (.cons l args g gs) := by
  rw [valid_branch, valid_cons]; rfl

theorem Valid.move (step : Move .selectedOnly R f e g h) (ok : Valid g) : Valid h := by
  induction step using Move.rec
      (motive_2 := fun _ (gs hs : Menu n Label SortName 0) _ => ValidMenu gs → hs.labels = gs.labels ∧ ValidMenu hs)
      (motive_3 := fun _ _ (gs hs : Menu n Label SortName 0) _ => ValidMenu gs → hs.labels = gs.labels ∧ ValidMenu hs) with
  | send => exact valid_offer.mpr (valid_offer.mp ok)
  | loss _ pos | recv pos | detect _ pos => exact ValidMenu.selected pos (valid_offer.mp ok).2
  | crash _ _ _ _ removed => exact ok.remove_role removed
  | unfold _ ih => exact ih ok.opened
  | ready _ _ _ ih | selected _ _ _ ih =>
    obtain ⟨labels, menu⟩ := valid_offer.mp ok
    obtain ⟨eq, children⟩ := ih menu
    exact valid_offer.mpr ⟨eq.symm ▸ labels, children⟩
  | pending _ bad => cases bad
  | nil => exact ⟨rfl, by assumption⟩
  | cons _ _ first rest =>
    rename_i valid
    obtain ⟨head, tail⟩ := valid_cons.mp valid
    obtain ⟨eq, after⟩ := rest tail
    exact ⟨by simp [Branches.labels, eq], valid_cons.mpr ⟨first head, after⟩⟩
  | here _ ih =>
    rename_i valid
    obtain ⟨head, tail⟩ := valid_cons.mp valid
    exact ⟨rfl, valid_cons.mpr ⟨ih head, tail⟩⟩
  | there _ ih =>
    rename_i valid
    obtain ⟨head, tail⟩ := valid_cons.mp valid
    obtain ⟨eq, after⟩ := ih tail
    exact ⟨by simp [Branches.labels, eq], valid_cons.mpr ⟨head, after⟩⟩

theorem Valid.step (ok : Valid g) (step : Reduces R f e g h) : Valid h := by
  cases step with
  | action _ _ act => exact ok.move act
  | failure _ _ _ removed => exact ok.remove_role removed

theorem Valid.run {trace} {f' : Failed n} (ok : Valid g)
    (run : Run (transition R) trace (f, g) (f', h)) : Valid h := by
  induction trace generalizing f g with
  | nil => cases run; exact ok
  | cons _ _ ih =>
    cases run with
    | @cons _ _ mid _ _ step suffix =>
      cases mid
      exact ih (ok.step step.1) suffix

end Mpst.CrashStop.Async.Protocol.Committed
