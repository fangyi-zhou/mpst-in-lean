import Mpst.CrashStop.Async.Projection.ViewValidity
import Mpst.Scoped.Syntax.Substitution

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Term Branches liftSubstitution liftRenaming)
variable {n d b : Nat} {Label SortName Guard : Type} {r : Fin n}

private theorem returns_rename {d b : Nat} (g : Runtime n Label SortName d)
    (ρ : Fin d → Fin b) (i : Fin b) (off : ∀ j, i ≠ ρ j) :
    returnsTo i (g.rename ρ) = false := by
  cases g with
  | «end» | branch => rfl
  | var j => simp [Term.rename, returnsTo, off j]
  | mu body =>
    apply returns_rename body (liftRenaming ρ) i.succ
    intro j
    cases j using Fin.cases with
    | zero => exact Fin.succ_ne_zero i
    | succ k => simpa [liftRenaming] using off k

private theorem returns_inj {d b : Nat} (g : Runtime n Label SortName d) (ρ : Fin d → Fin b)
    (inj : Function.Injective ρ) (i : Fin d) :
    returnsTo (ρ i) (g.rename ρ) = returnsTo i g := by
  cases g with
  | «end» | branch => rfl
  | var j => apply Bool.eq_iff_iff.mpr; simp [Term.rename, returnsTo, inj.eq_iff]
  | mu body =>
    apply returns_inj body (liftRenaming ρ) _ i.succ
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp [liftRenaming, inj.eq_iff, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private theorem returns_subst {d b : Nat} (g : Runtime n Label SortName d)
    (σ : Fin d → Runtime n Label SortName b) (i : Fin b) (j : Fin d)
    (eq : ∀ k, returnsTo i (σ k) = (j == k)) :
    returnsTo i (g.substitute σ) = returnsTo j g := by
  cases g with
  | «end» | branch => rfl
  | var k => exact eq k
  | mu body =>
    apply returns_subst body (liftSubstitution σ) i.succ j.succ
    intro k
    cases k using Fin.cases with
    | zero => apply Bool.eq_iff_iff.mpr; simp [liftSubstitution, returnsTo, Fin.succ_ne_zero]
    | succ k =>
      apply Bool.eq_iff_iff.mpr
      simp [liftSubstitution, returns_inj (σ k) Fin.succ (fun _ _ h => Fin.succ_inj.mp h) i, eq]

private theorem returns_top (g : Runtime n Label SortName (d+1))
    (σ : Fin d → Runtime n Label SortName b) :
    returnsTo 0 (g.substitute (liftSubstitution σ)) = returnsTo 0 g := by
  apply returns_subst
  intro k
  cases k using Fin.cases with
  | zero => rfl
  | succ j =>
    apply Bool.eq_iff_iff.mpr
    simp [liftSubstitution, returns_rename (σ j) Fin.succ 0 (fun i => (Fin.succ_ne_zero i).symm),
      Ne.symm (Fin.succ_ne_zero j)]

/-- Substitution images related even after weakening under further binders.
    This lets the same proof handle both renaming and substitution. -/
private def Images (p : ∀ {d}, Runtime n Label SortName d → Option (Term Guard (Option Label) SortName d))
    (σ : Fin d → Runtime n Label SortName b)
    (τ : Fin d → Term Guard (Option Label) SortName b) :=
  ∀ (i : Fin d) {m} (ρ : Fin b → Fin m), p ((σ i).rename ρ) = some ((τ i).rename ρ)

private theorem Images.lift {p : ∀ {d}, Runtime n Label SortName d →
    Option (Term Guard (Option Label) SortName d)} {σ : Fin d → Runtime n Label SortName b}
    {τ : Fin d → Term Guard (Option Label) SortName b} (rel : Images p σ τ)
    (var : ∀ {m} (i : Fin m), p (.var i) = some (.var i)) :
    Images p (liftSubstitution σ) (liftSubstitution τ) := by
  intro i m ρ
  cases i using Fin.cases with
  | zero => exact var _
  | succ j => simpa [liftSubstitution, Term.rename_rename] using rel j (ρ ∘ Fin.succ)

mutual
  private theorem focus_sub {d b : Nat} {σ τ : Fin d → Runtime n Label SortName b}
      (rel : Images (focus r) σ τ) (g : Runtime n Label SortName d) :
      focus r (g.substitute σ) = (focus r g).map (·.substitute τ) := by
    cases g with
    | «end» => rfl
    | var i => simpa [Term.substitute, focus] using rel i id
    | mu body =>
      simp only [Term.substitute, focus, focus_sub (rel.lift (fun _ => rfl)) body]
      cases focus r body with
      | none => rfl
      | some u =>
        simp [rebind, returns_top]
        split <;> rfl
    | branch p l args a gs =>
      cases p with
      | ready =>
        simp only [Term.substitute, focus, focus_sub rel a, focus_rest_sub rel gs]
        cases focus r a <;> cases focusRest r gs <;> rfl
      | pending c j =>
        simp only [Term.substitute, focus, focus_sub rel a, focus_rest_sub rel gs]
        split
        · cases focus r a <;> cases focusRest r gs <;> rfl
        · cases j with
          | zero => rfl
          | succ i => exact focus_at_sub rel gs i

  private theorem focus_rest_sub {d b : Nat} {σ τ : Fin d → Runtime n Label SortName b}
      (rel : Images (focus r) σ τ) (gs : Menu n Label SortName d) :
      focusRest r (gs.substitute σ) = (focusRest r gs).map (·.substitute τ) := by
    cases gs with
    | nil => rfl
    | cons _ _ a rest =>
      simp only [Branches.substitute, focusRest, focus_sub rel a, focus_rest_sub rel rest]
      cases focus r a <;> cases focusRest r rest <;> rfl

  private theorem focus_at_sub {d b : Nat} {σ τ : Fin d → Runtime n Label SortName b}
      (rel : Images (focus r) σ τ) (gs : Menu n Label SortName d) (j : Nat) :
      focusAt r j (gs.substitute σ) = (focusAt r j gs).map (·.substitute τ) := by
    cases gs with
    | nil => rfl
    | cons _ _ a rest =>
      cases j with
      | zero => exact focus_sub rel a
      | succ i => exact focus_at_sub rel rest i
end

private theorem data_sub (gs : Choices n Label SortName d) (τ : Fin d → Global n Label SortName b) :
    dataOnly (gs.substitute τ) = (dataOnly gs).substitute τ := by
  cases gs with
  | nil => rfl
  | cons l _ _ rest =>
    cases l <;> simp [Branches.substitute, dataOnly, data_sub rest]

private theorem offer_sub (c : Scoped.Channel (Fin n)) (gs : Choices n Label SortName d)
    (τ : Fin d → Global n Label SortName b) :
    offer c (gs.substitute τ) = (offer c gs).map (·.substitute τ) := by
  cases gs <;> rfl

private theorem selected_sub (j : Nat) (gs : Choices n Label SortName d)
    (τ : Fin d → Global n Label SortName b) :
    selected j (gs.substitute τ) = (selected j gs).map (·.substitute τ) := by
  induction j generalizing gs with
  | zero => cases gs <;> rfl
  | succ j ih =>
    cases gs with
    | nil => rfl
    | cons _ _ _ rest => exact ih rest

mutual
  private theorem view_sub {d b : Nat} {σ : Fin d → Runtime n Label SortName b}
      {τ : Fin d → Global n Label SortName b} (rel : Images (view r) σ τ)
      (g : Runtime n Label SortName d) :
      view r (g.substitute σ) = (view r g).map (·.substitute τ) := by
    cases g with
    | «end» => rfl
    | var i => simpa [Term.substitute, view] using rel i id
    | mu body =>
      simp only [Term.substitute, view, view_sub (rel.lift (fun _ => rfl)) body]
      cases view r body <;> rfl
    | branch p l args a gs =>
      simp only [Term.substitute, view, view_sub rel a, view_rest_sub rel gs]
      cases view r a with
      | none => rfl
      | some u =>
        cases viewRest r gs with
        | none => rfl
        | some us =>
          cases p with
          | ready c =>
            by_cases h : r = c.sender
            · subst r
              simpa [Branches.substitute] using (congrArg (offer c) (data_sub (.cons l args u us) τ)).trans
                (offer_sub c (dataOnly (.cons l args u us)) τ)
            · simpa [h, Branches.substitute] using offer_sub c (.cons l args u us) τ
          | pending c j =>
            by_cases h : r = c.sender
            · simpa [h, Branches.substitute] using selected_sub j (.cons l args u us) τ
            · simpa [h, Branches.substitute] using offer_sub c (.cons l args u us) τ

  private theorem view_rest_sub {d b : Nat} {σ : Fin d → Runtime n Label SortName b}
      {τ : Fin d → Global n Label SortName b} (rel : Images (view r) σ τ)
      (gs : Menu n Label SortName d) :
      viewRest r (gs.substitute σ) = (viewRest r gs).map (·.substitute τ) := by
    cases gs with
    | nil => rfl
    | cons _ _ a rest =>
      simp only [Branches.substitute, viewRest, view_sub rel a, view_rest_sub rel rest]
      cases view r a <;> cases viewRest r rest <;> rfl
end

theorem focus_open {body u : Runtime n Label SortName 1} (seen : focus r body = some u) :
    focus r body.unfold = some (u.substitute (Fin.cases (rebind body u) .var)) := by
  have rel : Images (focus r) (Fin.cases (.mu body) .var) (Fin.cases (rebind body u) .var) := by
    intro i m ρ
    cases i using Fin.cases with
    | succ j => exact Fin.elim0 j
    | zero =>
      rw [Term.rename_eq_substitute, Term.rename_eq_substitute]
      have vars : Images (Label := Label) (SortName := SortName) (focus r) (fun i => .var (ρ i)) (fun i => .var (ρ i)) :=
        fun _ _ _ => rfl
      simpa [focus, seen] using focus_sub vars (.mu body)
  rw [Term.unfold, focus_sub rel, seen]
  rfl

theorem view_open {u : Runtime n Label SortName 1} {v : Global n Label SortName 1}
    (seen : view r u = some v) {g : Runtime n Label SortName 0} {w : Global n Label SortName 0}
    (image : view r g = some w) :
    view r (u.substitute (Fin.cases g .var)) = some (v.substitute (Fin.cases w .var)) := by
  have rel : Images (view r) (Fin.cases g .var) (Fin.cases w .var) := by
    intro i m ρ
    cases i using Fin.cases with
    | succ j => exact Fin.elim0 j
    | zero =>
      rw [Term.rename_eq_substitute, Term.rename_eq_substitute]
      have vars : Images (Label := Label) (SortName := SortName) (view r) (fun i => .var (ρ i)) (fun i => .var (ρ i)) :=
        fun _ _ _ => rfl
      simpa [image] using view_sub vars g
  rw [view_sub rel, seen]
  rfl

end Mpst.CrashStop.Async.Protocol.Committed
