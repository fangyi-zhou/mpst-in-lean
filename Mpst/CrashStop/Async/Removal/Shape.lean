import Mpst.CrashStop.Async.Removal.RemovalQueues
import Mpst.CrashStop.Async.Core.CommittedStep

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Branches Term)
variable {n d b : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {quiet : Bool} {reliable : Fin n → Bool}

/-- A binder may contain detection markers but cannot store a data
    message. Otherwise every unfolding would create a fresh queue entry. -/
def PhaseOK (R : Fin n → Prop) (f : Failed n) (quiet : Bool) :
    Scoped.Async.Phase (Fin n) → List (Option Label) → Prop
  | .ready c, labels => f c.sender = false ∧ (¬ R c.sender → none ∈ labels) ∧
      labels.any Option.isSome
  | .pending c j, labels => f c.receiver = false ∧
      ∃ k, labels[j]? = some k ∧ (k = none → f c.sender = true) ∧ (quiet → k = none)

mutual
  def Shape (R : Fin n → Prop) (f : Failed n) (quiet : Bool) :
      {d : Nat} → Runtime n Label SortName d → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => Shape R f true body
    | _, .branch p l sorts g gs =>
      PhaseOK R f quiet p (l :: gs.labels) ∧ (l = none → sorts = []) ∧
        Shape R f quiet g ∧ MenuShape R f quiet gs

  def MenuShape (R : Fin n → Prop) (f : Failed n) (quiet : Bool) :
      {d : Nat} → Menu n Label SortName d → Prop
    | _, .nil => True
    | _, .cons l sorts g gs =>
      (l = none → sorts = []) ∧ Shape R f quiet g ∧ MenuShape R f quiet gs
end

private theorem initial_labels : ∀ {d : Nat} (as' : Choices n Label SortName d),
    (Scoped.Async.initialAlternatives as').labels = as'.labels
  | _, .nil => rfl
  | _, .cons _ _ _ rest => by simp [Scoped.Async.initialAlternatives, Branches.labels, initial_labels rest]

mutual
  theorem initial_shape {d : Nat} {quiet : Bool} {a : Global n Label SortName d}
      (ok : covered reliable a) :
      Shape (fun i => reliable i) (fun _ => false) quiet (Scoped.Async.initial a) := by
    cases a with
    | «end» | var => trivial
    | mu body => exact initial_shape (a := body) (quiet := true) ok
    | branch c l args g gs =>
      simp only [covered, Bool.and_eq_true, Bool.or_eq_true] at ok
      simp only [Scoped.Async.initial, Shape, PhaseOK, initial_labels]
      refine ⟨⟨trivial, ?_, ok.1.1.1.1⟩, ?_, initial_shape ok.1.2, initial_menu_shape ok.2⟩
      · intro dead
        obtain ⟨k, mem, none⟩ := List.any_eq_true.mp (ok.1.1.1.2.resolve_left dead)
        cases k with
        | none => exact mem
        | some => cases none
      · intro eq; simpa [eq] using ok.1.1.2
  theorem initial_menu_shape {d : Nat} {quiet : Bool} {as' : Choices n Label SortName d}
      (ok : coveredRest reliable as') :
      MenuShape (fun i => reliable i) (fun _ => false) quiet (Scoped.Async.initialAlternatives as') := by
    cases as' with
    | nil => trivial
    | cons =>
      simp only [coveredRest, Bool.and_eq_true, Bool.or_eq_true] at ok
      refine ⟨?_, initial_shape ok.1.2, initial_menu_shape ok.2⟩
      intro eq; simpa [eq] using ok.1.1
end

mutual
  theorem Shape.tagged {d : Nat} {quiet : Bool} {g : Runtime n Label SortName d}
      (ok : Shape R f quiet g) : Tagged g := by
    cases g with
    | «end» | var => trivial
    | mu body => exact Shape.tagged (g := body) (quiet := true) ok
    | branch => exact ⟨ok.2.1, Shape.tagged ok.2.2.1, MenuShape.tagged ok.2.2.2⟩
  theorem MenuShape.tagged {d : Nat} {quiet : Bool} {gs : Menu n Label SortName d}
      (ok : MenuShape R f quiet gs) : TaggedMenu gs := by
    cases gs with
    | nil => trivial
    | cons => exact ⟨ok.1, Shape.tagged ok.2.1, MenuShape.tagged ok.2.2⟩
end

private theorem labels_rename {d b : Nat} (rho : Fin d → Fin b) (gs : Menu n Label SortName d) :
    (gs.rename rho).labels = gs.labels := by
  cases gs with
  | nil => rfl
  | cons _ _ _ rest => simp [Branches.rename, Branches.labels, labels_rename rho rest]

private theorem labels_subst {d b : Nat} (σ : Fin d → Runtime n Label SortName b)
    (gs : Menu n Label SortName d) : (gs.substitute σ).labels = gs.labels := by
  cases gs with
  | nil => rfl
  | cons _ _ _ rest => simp [Branches.substitute, Branches.labels, labels_subst σ rest]

mutual
  theorem Shape.rename {d b : Nat} {quiet : Bool} {g : Runtime n Label SortName d}
      (ok : Shape R f quiet g) (rho : Fin d → Fin b) : Shape R f quiet (g.rename rho) := by
    cases g with
    | «end» | var => trivial
    | mu body => exact Shape.rename (g := body) (quiet := true) ok (Scoped.liftRenaming rho)
    | branch =>
      simp only [Term.rename, Shape, labels_rename]
      exact ⟨ok.1, ok.2.1, Shape.rename ok.2.2.1 rho, MenuShape.rename ok.2.2.2 rho⟩
  theorem MenuShape.rename {d b : Nat} {quiet : Bool} {gs : Menu n Label SortName d}
      (ok : MenuShape R f quiet gs) (rho : Fin d → Fin b) : MenuShape R f quiet (gs.rename rho) := by
    cases gs with
    | nil => trivial
    | cons => exact ⟨ok.1, Shape.rename ok.2.1 rho, MenuShape.rename ok.2.2 rho⟩
end

mutual
  theorem Shape.substitute {d b : Nat} {quiet : Bool} {g : Runtime n Label SortName d}
      (ok : Shape R f quiet g) {σ : Fin d → Runtime n Label SortName b}
      (valid : ∀ i q, Shape R f q (σ i)) : Shape R f quiet (g.substitute σ) := by
    cases g with
    | «end» => trivial
    | var i => exact valid i _
    | mu body =>
      apply Shape.substitute (g := body) (quiet := true) (σ := Scoped.liftSubstitution σ) ok
      intro i q
      cases i using Fin.cases with
      | zero => trivial
      | succ i => exact (valid i q).rename Fin.succ
    | branch =>
      simp only [Term.substitute, Shape, labels_subst]
      exact ⟨ok.1, ok.2.1, Shape.substitute ok.2.2.1 valid, MenuShape.substitute ok.2.2.2 valid⟩
  theorem MenuShape.substitute {d b : Nat} {quiet : Bool} {gs : Menu n Label SortName d}
      (ok : MenuShape R f quiet gs) {σ : Fin d → Runtime n Label SortName b}
      (valid : ∀ i q, Shape R f q (σ i)) : MenuShape R f quiet (gs.substitute σ) := by
    cases gs with
    | nil => trivial
    | cons => exact ⟨ok.1, Shape.substitute ok.2.1 valid, MenuShape.substitute ok.2.2 valid⟩
end

theorem Shape.opened {body : Runtime n Label SortName (d+1)}
    (ok : Shape R f quiet (.mu body)) : Shape R f true body.unfold := by
  apply Shape.substitute (g := body) (quiet := true) (σ := Fin.cases (.mu body) Term.var) ok
  intro i q
  cases i using Fin.cases with
  | zero => exact ok
  | succ => trivial

mutual
  theorem Shape.relax {d : Nat} {g : Runtime n Label SortName d} (ok : Shape R f true g) :
      Shape R f false g := by
    cases g with
    | «end» | var => trivial
    | mu => exact ok
    | branch p =>
      refine ⟨?_, ok.2.1, Shape.relax ok.2.2.1, MenuShape.relax ok.2.2.2⟩
      cases p with
      | ready => exact ok.1
      | pending =>
        obtain ⟨live, k, idx, dead, _⟩ := ok.1
        exact ⟨live, k, idx, dead, by simp⟩
  theorem MenuShape.relax {d : Nat} {gs : Menu n Label SortName d} (ok : MenuShape R f true gs) :
      MenuShape R f false gs := by
    cases gs with
    | nil => trivial
    | cons => exact ⟨ok.1, Shape.relax ok.2.1, MenuShape.relax ok.2.2⟩
end

theorem tagged_initial {a : Global n Label SortName d} (ok : covered reliable a) :
    Tagged (Scoped.Async.initial a) :=
  (initial_shape (quiet := false) ok).tagged

theorem at_label {gs : Menu n Label SortName d} {k args g j}
    (pos : Scoped.Async.At k args g j gs) : gs.labels[j]? = some k := by
  induction pos with
  | here => rfl
  | there _ ih => exact ih

theorem MenuShape.atPos {gs : Menu n Label SortName d} {k args g j}
    (ok : MenuShape R f quiet gs) (pos : Scoped.Async.At k args g j gs) :
    (k = none → args = []) ∧ Shape R f quiet g := by
  induction pos with
  | here => exact ⟨ok.1, ok.2.1⟩
  | there _ ih => exact ih ok.2.2

theorem label_at {d : Nat} {gs : Menu n Label SortName d} {k j}
    (idx : gs.labels[j]? = some k) : ∃ args g, Scoped.Async.At k args g j gs := by
  induction j generalizing gs with
  | zero =>
    cases gs with
    | nil => cases idx
    | cons => cases idx; exact ⟨_, _, .here⟩
  | succ i ih =>
    cases gs with
    | nil => cases idx
    | cons _ _ _ tail =>
      obtain ⟨_, _, pos⟩ := ih (gs := tail) idx
      exact ⟨_, _, .there pos⟩

mutual
  theorem Shape.empty_queues {q : Buffers n Label SortName} {g : Runtime n Label SortName 0}
      (ok : Shape R f true g) (empty : EmptyLive f q) : SelectedQueues f q g := by
    cases g with
    | «end» => exact .done empty
    | mu => exact .loop empty
    | var i => exact Fin.elim0 i
    | branch p l sorts a gs =>
      have all := SelectedAll.cons (l := l) (sorts := sorts)
        (Shape.empty_queues ok.2.2.1 empty) (MenuShape.empty_queues ok.2.2.2 empty)
      cases p with
      | ready c => exact .ready (empty (channel c)) all
      | pending c j =>
        obtain ⟨live, k, idx, _, quiet⟩ := ok.1
        obtain rfl := quiet rfl
        obtain ⟨args, _, pos⟩ := label_at (gs := .cons l sorts a gs) idx
        have eq := (MenuShape.atPos (gs := .cons l sorts a gs) (R := R) (f := f)
          (quiet := true) ok.2 pos).1 rfl
        subst args
        exact .detect pos (empty (channel c) live) (all.atIndex pos)
  theorem MenuShape.empty_queues {q : Buffers n Label SortName} {gs : Menu n Label SortName 0}
      (ok : MenuShape R f true gs) (empty : EmptyLive f q) : SelectedAll f q gs := by
    cases gs with
    | nil => exact .nil
    | cons => exact .cons (Shape.empty_queues ok.2.1 empty) (MenuShape.empty_queues ok.2.2 empty)
end

end Mpst.CrashStop.Async.Protocol.Committed
