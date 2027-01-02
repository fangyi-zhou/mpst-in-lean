import Mpst.CrashStop.Async.Projection.ViewSubstitution

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Term Branches liftSubstitution liftRenaming)
open Scoped.Async (At)
variable {n d b : Nat} {Label SortName : Type} {r : Fin n}

/-- A chain of binders with no communication. -/
def Spine : {d : Nat} → Runtime n Label SortName d → Prop
  | _, .end | _, .var _ => True
  | _, .mu body => Spine body
  | _, .branch .. => False

def ClosedSpine (g : Runtime n Label SortName d) :=
  Spine g ∧ ∀ i, returnsTo i g = false

theorem Spine.use {d : Nat} {g : Runtime n Label SortName d} (ok : Spine g) (i : Fin d) :
    g.usesVar i = returnsTo i g := by
  cases g with
  | «end» => rfl
  | branch => cases ok
  | var j => apply Bool.eq_iff_iff.mpr; simp [Term.usesVar, returnsTo]; exact eq_comm
  | mu body => exact Spine.use (g := body) ok i.succ

theorem Spine.rename {d b : Nat} {g : Runtime n Label SortName d} (ok : Spine g)
    (ρ : Fin d → Fin b) : Spine (g.rename ρ) := by
  cases g with
  | «end» | var => trivial
  | branch => cases ok
  | mu body => exact Spine.rename (g := body) ok (liftRenaming ρ)

theorem Spine.subst {d b : Nat} {g : Runtime n Label SortName d}
    (spine : Spine g) (σ : Fin d → Runtime n Label SortName b)
    (safe : ∀ i, returnsTo i g → Spine (σ i)) : Spine (g.substitute σ) := by
  cases g with
  | «end» => trivial
  | branch => cases spine
  | var i => exact safe i (by simp [returnsTo])
  | mu body =>
    apply Spine.subst (g := body) spine (liftSubstitution σ)
    intro i back
    cases i using Fin.cases with
    | zero => trivial
    | succ j => exact (safe j back).rename Fin.succ

theorem ClosedSpine.subst {g : Runtime n Label SortName d}
    (ok : ClosedSpine g) (σ : Fin d → Runtime n Label SortName b) : ClosedSpine (g.substitute σ) := by
  have spine := ok.1.subst σ (fun i back => by rw [ok.2] at back; contradiction)
  refine ⟨spine, fun i => ?_⟩
  rw [← spine.use, Bool.eq_false_iff, ne_eq, Term.usesVar_substitute_iff]
  simp [ok.1.use, ok.2]

theorem ClosedSpine.rename {g : Runtime n Label SortName d}
    (ok : ClosedSpine g) (ρ : Fin d → Fin b) : ClosedSpine (g.rename ρ) := by
  rw [Term.rename_eq_substitute]
  exact ok.subst _

mutual
  /-- On a survivor's view, an existing menu can lose a hidden prefix
      but never a visible alternative. Only closed silent loops collapse. -/
  inductive Prune (r : Fin n) : {d : Nat} →
      Runtime n Label SortName d → Runtime n Label SortName d → Prop where
    | done {d : Nat} : Prune r (.end : Runtime n Label SortName d) .end
    | var {d : Nat} {i : Fin d} : Prune r (.var i) (.var i)
    | loop {d : Nat} {a b : Runtime n Label SortName (d+1)} :
        Prune r a b → Prune r (.mu a) (.mu b)
    | stop {d : Nat} {a b : Runtime n Label SortName (d+1)} :
        Prune r a b → ClosedSpine (.mu b) → Prune r (.mu a) .end
    | keep {d : Nat} {c : Scoped.Channel (Fin n)} {a b : Runtime n Label SortName d} {gs hs : Menu n Label SortName d} :
        Prune r a b → PruneMenu r gs hs →
        Prune r (.branch (.ready c) l sorts a gs) (.branch (.ready c) l sorts b hs)
    | skip {d : Nat} {c : Scoped.Channel (Fin n)} {a b u : Runtime n Label SortName d} {gs : Menu n Label SortName d} :
        r ≠ c.sender → r ≠ c.receiver → At k args u j (.cons l sorts a gs) →
        Prune r u b → Prune r (.branch (.ready c) l sorts a gs) b

  inductive PruneMenu (r : Fin n) : {d : Nat} →
      Menu n Label SortName d → Menu n Label SortName d → Prop where
    | nil {d : Nat} : PruneMenu r (.nil : Menu n Label SortName d) .nil
    | cons {d : Nat} {a b : Runtime n Label SortName d} {gs hs : Menu n Label SortName d} :
        Prune r a b → PruneMenu r gs hs → PruneMenu r (.cons l sorts a gs) (.cons l sorts b hs)
end

variable {a z : Runtime n Label SortName d} {gs hs : Menu n Label SortName d}

private theorem at_rename {k args i} (pos : At k args a i gs) (ρ : Fin d → Fin b) :
    At k args (a.rename ρ) i (gs.rename ρ) := by
  induction pos with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem at_subst {k args i} (pos : At k args a i gs) (σ : Fin d → Runtime n Label SortName b) :
    At k args (a.substitute σ) i (gs.substitute σ) := by
  induction pos with
  | here => exact .here
  | there _ ih => exact .there ih

theorem Prune.rename (cut : Prune r a z) (ρ : Fin d → Fin b) :
    Prune r (a.rename ρ) (z.rename ρ) := by
  induction cut using Prune.rec
    (motive_2 := fun {d} gs hs _ => ∀ {b} (ρ : Fin d → Fin b), PruneMenu r (gs.rename ρ) (hs.rename ρ))
    generalizing b with
  | done => exact .done
  | var => exact .var
  | loop _ ih => exact .loop (ih (liftRenaming ρ))
  | stop _ silent ih => exact .stop (ih (liftRenaming ρ)) (silent.rename ρ)
  | keep _ _ first rest => exact .keep (first ρ) (rest ρ)
  | skip src dst pos _ ih => exact .skip src dst (at_rename pos ρ) (ih ρ)
  | nil => intros; exact .nil
  | cons _ _ first rest => exact .cons (first _) (rest _)

theorem Prune.subst (cut : Prune r a z) {σ τ : Fin d → Runtime n Label SortName b}
    (images : ∀ i, Prune r (σ i) (τ i)) : Prune r (a.substitute σ) (z.substitute τ) := by
  have lift {d b : Nat} {σ τ : Fin d → Runtime n Label SortName b}
      (rel : ∀ i, Prune r (σ i) (τ i)) (i : Fin (d+1)) :
      Prune r (liftSubstitution σ i) (liftSubstitution τ i) := by
    cases i using Fin.cases with
    | zero => exact .var
    | succ j => exact (rel j).rename Fin.succ
  induction cut using Prune.rec
    (motive_2 := fun {d} gs hs _ => ∀ {b} {σ τ : Fin d → Runtime n Label SortName b},
      (∀ i, Prune r (σ i) (τ i)) → PruneMenu r (gs.substitute σ) (hs.substitute τ))
    generalizing b with
  | done => exact .done
  | var => exact images _
  | loop _ ih => exact .loop (ih (lift images))
  | stop _ silent ih => exact .stop (ih (lift images)) (silent.subst τ)
  | keep _ _ first rest => exact .keep (first images) (rest images)
  | skip src dst pos _ ih => exact .skip src dst (at_subst pos σ) (ih images)
  | nil => intros; exact .nil
  | cons _ _ first rest =>
    rename_i rel
    exact .cons (first rel) (rest rel)

theorem Prune.opened {a z : Runtime n Label SortName 1} (cut : Prune r a z) :
    Prune r a.unfold z.unfold := by
  apply cut.subst
  intro i
  cases i using Fin.cases with
  | zero => exact .loop cut
  | succ => exact .var

end Mpst.CrashStop.Async.Protocol.Committed
