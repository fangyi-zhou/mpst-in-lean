import Mpst.CrashStop.Async.ShapePreservation

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Term Branches)
variable {n d : Nat} {Label SortName : Type} {f : Failed n} {r : Fin n}

private theorem flags_iff {d : Nat} (g : Runtime n Label SortName d)
    (flags : Fin d → Bool) : g.guardedFrom flags ↔ g.guarded ∧
      ∀ i, returnsTo i g → flags i := by
  cases g with
  | «end» => simp [Term.guarded, Term.guardedFrom, returnsTo]
  | var j => simp [Term.guarded, Term.guardedFrom, returnsTo]
  | branch => simp [Term.guarded, Term.guardedFrom, returnsTo]
  | mu body =>
    change body.guardedFrom (Fin.cases false flags) = true ↔
      body.guardedFrom (Fin.cases false (fun _ => true)) = true ∧ _
    rw [flags_iff body, flags_iff body]
    constructor
    · rintro ⟨valid, all⟩
      refine ⟨⟨valid, ?_⟩, fun i => all i.succ⟩
      intro i back
      cases i using Fin.cases with
      | zero => exact all 0 back
      | succ => rfl
    · rintro ⟨⟨valid, top⟩, rest⟩
      refine ⟨valid, ?_⟩
      intro i back
      cases i using Fin.cases with
      | zero => exact top 0 back
      | succ j => exact rest j back

theorem guarded_mu_iff {body : Runtime n Label SortName (d+1)} :
    (Term.mu body).guarded ↔ body.guarded ∧ returnsTo 0 body = false := by
  rw [Term.guarded, Term.guardedFrom, flags_iff]
  constructor
  · rintro ⟨valid, flags⟩
    exact ⟨valid, Bool.eq_false_iff.mpr (fun back => Bool.noConfusion (flags 0 back))⟩
  · rintro ⟨valid, no⟩
    refine ⟨valid, ?_⟩
    intro i back
    cases i using Fin.cases with
    | zero => rw [no] at back; cases back
    | succ => rfl

private theorem silent_return {d : Nat} {g : Runtime n Label SortName d} {i : Fin d}
    (back : returnsTo i g) :
    (∀ p, Scoped.Async.Association.hasParticipant p g = false) ∧
      ∀ j, i ≠ j → g.usesVar j = false := by
  cases g with
  | «end» | branch => cases back
  | var j =>
    have eq : i = j := by simpa [returnsTo] using back
    subst j
    exact ⟨fun _ => rfl, fun j ne => by simp [Term.usesVar, ne]⟩
  | mu body =>
    obtain ⟨off, unused⟩ := silent_return (g := body) (i := i.succ) back
    exact ⟨off, fun j ne => unused j.succ (by simpa using ne)⟩

theorem collapse_silent {body : Runtime n Label SortName (d+1)} (back : returnsTo 0 body) :
    collapse f (.mu body) = .end := by
  obtain ⟨off, unused⟩ := silent_return back
  have absent : ∀ p, Scoped.Async.Association.hasParticipant p (.mu body) = false := off
  have closed : ∀ j, (Term.mu body).usesVar j = false :=
    fun j => unused j.succ (Fin.succ_ne_zero j).symm
  simp [collapse, absent, closed]

variable [DecidableEq Label]

def Valid (g : Runtime n Label SortName d) := g.guarded ∧ g.distinctLabels

def ValidMenu (gs : Menu n Label SortName d) := gs.guarded ∧ gs.distinctAlternatives

theorem valid_branch {p l args} {g : Runtime n Label SortName d} {gs} :
    Valid (.branch p l args g gs) ↔
      (l :: gs.labels).Nodup ∧ Valid g ∧ ValidMenu gs := by
  change ((g.guarded && gs.guarded) = true ∧ _) ↔ _
  simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq, Valid, ValidMenu]
  grind

theorem valid_cons {l args} {g : Runtime n Label SortName d} {gs} :
    ValidMenu (.cons l args g gs) ↔ Valid g ∧ ValidMenu gs := by
  simp only [ValidMenu, Valid, Branches.guarded_cons, Branches.distinctAlternatives, Bool.and_eq_true]
  grind

theorem ValidMenu.atIndex {gs : Menu n Label SortName d} {h j}
    (ok : ValidMenu gs) (eq : atIndex j gs = some h) : Valid h := by
  induction j generalizing gs with
  | zero =>
    cases gs with
    | nil => cases eq
    | cons => cases eq; exact (valid_cons.mp ok).1
  | succ i ih =>
    cases gs with
    | nil => cases eq
    | cons => exact ih (valid_cons.mp ok).2 eq

theorem valid_mu {body : Runtime n Label SortName (d+1)} :
    Valid (.mu body) ↔ Valid body ∧ returnsTo 0 body = false := by
  simp only [Valid, guarded_mu_iff, Term.distinctLabels]
  grind

theorem Valid.collapse_mu {body : Runtime n Label SortName (d+1)}
    (ok : Valid body) : Valid (collapse f (.mu body)) := by
  cases eq : returnsTo 0 body with
  | true => rw [collapse_silent eq]; exact ⟨rfl, rfl⟩
  | false =>
    unfold collapse
    split
    · exact valid_mu.mpr ⟨ok, eq⟩
    · exact ⟨rfl, rfl⟩

mutual
  theorem Valid.remove_role {d : Nat} {g h : Runtime n Label SortName d}
      (ok : Valid g) (cut : remove f r g = some h) : Valid h := by
    cases g with
    | «end» | var => cases cut; exact ok
    | mu body =>
      simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at cut
      obtain ⟨_, child, rfl⟩ := cut
      exact (Valid.remove_role (valid_mu.mp ok).1 child).collapse_mu
    | branch p l args a gs =>
      obtain ⟨unique, first, tail⟩ := valid_branch.mp ok
      simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at cut
      obtain ⟨b, eq, hs, rest, out⟩ := cut
      have vb := Valid.remove_role first eq
      obtain ⟨labels, vh⟩ := ValidMenu.remove_role tail rest
      have menu : ValidMenu (.cons l args b hs) := valid_cons.mpr ⟨vb, vh⟩
      have keep (phase) : Valid (.branch phase l args b hs) :=
        valid_branch.mpr ⟨by rwa [labels], vb, vh⟩
      cases p with
      | ready c =>
        by_cases dead : r = c.sender
        · simp only [dead, ↓reduceIte, Option.bind_eq_some_iff] at out
          obtain ⟨j, _, final⟩ := out
          split at final
          · exact menu.atIndex final
          · cases final; exact keep _
        · simp [dead] at out; subst h; exact keep _
      | pending c j =>
        simp only at out
        split at out
        · exact menu.atIndex out
        · cases out; exact keep _
  theorem ValidMenu.remove_role {d : Nat} {gs hs : Menu n Label SortName d}
      (ok : ValidMenu gs) (cut : removeRest f r gs = some hs) :
      hs.labels = gs.labels ∧ ValidMenu hs := by
    cases gs with
    | nil => cases cut; exact ⟨rfl, ok⟩
    | cons =>
      simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at cut
      obtain ⟨_, first, _, tail, rfl⟩ := cut
      obtain ⟨vg, vgs⟩ := valid_cons.mp ok
      obtain ⟨labels, rest⟩ := ValidMenu.remove_role vgs tail
      exact ⟨by simp [Branches.labels, labels], valid_cons.mpr ⟨Valid.remove_role vg first, rest⟩⟩
end

end Mpst.CrashStop.Async.Protocol.Committed
