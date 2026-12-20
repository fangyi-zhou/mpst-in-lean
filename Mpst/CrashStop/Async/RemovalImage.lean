import Mpst.CrashStop.Async.SurvivingMenu

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
open Scoped (Branches)
variable {n d : Nat} {Label SortName : Type} {i r : Fin n} {c : Scoped.Channel (Fin n)}
  {R : Fin n → Prop} {f : Failed n} {q : Bool}
  {g h b : Runtime n Label SortName d} {gs hs : Menu n Label SortName d}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}

private theorem at_index (eq : atIndex j hs = some b) : ∃ k args, At k args b j hs := by
  induction j generalizing hs with
  | zero =>
    cases hs with
    | nil => cases eq
    | cons => cases eq; exact ⟨_, _, .here⟩
  | succ j ih =>
    cases hs with
    | nil => cases eq
    | cons _ _ _ rest =>
      obtain ⟨_, _, pos⟩ := ih (hs := rest) eq
      exact ⟨_, _, .there pos⟩

private theorem at_recovery {hs : Menu n Label SortName d} {j : Nat}
    (eq : recoveryIndex hs = some j) : ∃ args b, At none args b j hs := by
  cases hs with
  | nil => cases eq
  | cons k _ _ rest =>
    cases k with
    | none => cases eq; exact ⟨_, _, .here⟩
    | some =>
      simp [recoveryIndex] at eq
      obtain ⟨_, found, rfl⟩ := eq
      obtain ⟨_, _, pos⟩ := at_recovery found
      exact ⟨_, _, .there pos⟩

private theorem pending_drop (pair : SurvivesMenu i (.cons l sorts g gs) hs)
    (dst : i ≠ c.receiver) (pos : At k args b j hs) :
    Survives i (.branch (.pending c j) l sorts g gs) b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pick⟩ := pair
  obtain ⟨_, _, _, prev, _, first, rest⟩ := pick pos
  exact ⟨_, _, (sees_selected dst prev).mpr first, rest⟩

private theorem pending_keep (pair : SurvivesMenu i (.cons l sorts g gs) (.cons l sorts h hs))
    (pos : At k args b j (.cons l sorts h hs)) :
    Survives i (.branch (.pending c j) l sorts g gs) (.branch (.pending c j) l sorts h hs) := by
  by_cases dst : i = c.receiver
  · subst i
    obtain ⟨_, _, first, second, cut⟩ := pair.ready (c := c) (fun e => (c.distinct e.symm).elim)
    exact ⟨_, _, sees_receiver.mpr first, sees_receiver.mpr second, cut⟩
  · obtain ⟨_, _, first, second, cut⟩ := pending_drop pair dst pos
    exact ⟨_, _, first, (sees_selected dst pos).mpr second, cut⟩

private theorem select_recovery (pair : SurvivesMenu i (.cons l sorts g gs) (.cons l sorts h hs))
    (src : i ≠ c.sender) (found : recoveryIndex (.cons l sorts h hs) = some j) :
    Survives i (.branch (.ready c) l sorts g gs) (.branch (.pending c j) l sorts h hs) := by
  by_cases dst : i = c.receiver
  · subst i
    obtain ⟨_, _, first, second, cut⟩ := pair.ready (c := c) (fun e => (src e).elim)
    exact ⟨_, _, first, sees_receiver.mpr second, cut⟩
  · obtain ⟨_, _, pos⟩ := at_recovery found
    obtain ⟨_, _, first, second, cut⟩ := pair.skip src dst pos
    exact ⟨_, _, first, (sees_selected dst pos).mpr second, cut⟩

variable [DecidableEq Label]

mutual
  theorem survives_removal {d : Nat} {q : Bool} {g h : Runtime n Label SortName d}
      (shape : Shape R f q g) (valid : Valid g) (unreliable : ¬ R r)
      (live : f i = false) (other : i ≠ r) (removed : remove f r g = some h) :
      Survives i g h := by
    cases g with
    | «end» => cases removed; exact ⟨_, _, sees_end, sees_end, .done⟩
    | var x =>
      cases removed
      have seen : Sees i (.var x : Runtime n Label SortName d) (.var x) :=
        ⟨.var x, .var x, rfl, rfl, rfl, fun _ => rfl⟩
      exact ⟨_, _, seen, seen, .var⟩
    | mu body =>
      obtain ⟨b, eq, after⟩ := Shape.remove_role (g := body) (quiet := true) shape unreliable
      simp [remove, eq] at removed
      subst h
      have ok := (valid_mu.mp valid).1
      exact (survives_removal (q := true) shape ok unreliable live other eq).loop
        valid (ok.remove_role eq) after
    | branch p l sorts a gs =>
      obtain ⟨phase, _, sa, ss⟩ := shape
      obtain ⟨_, va, vs⟩ := valid_branch.mp valid
      simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at removed
      obtain ⟨b, first, hs, tail, out⟩ := removed
      have pair := SurvivesMenu.cons (l := l) (sorts := sorts)
        (survives_removal sa va unreliable live other first)
        (survives_rest ss vs unreliable live other tail)
      cases p with
      | ready c =>
        by_cases dead : r = c.sender
        · subst r
          simp only [↓reduceIte, Option.bind_eq_some_iff] at out
          obtain ⟨j, found, final⟩ := out
          split at final
          · rename_i failed
            obtain ⟨_, _, pos⟩ := at_index final
            exact pair.skip other (by intro eq; subst i; rw [live] at failed; contradiction) pos
          · cases final; exact select_recovery pair other found
        · simp [dead] at out
          subst h
          exact pair.ready fun _ => phase.2.2
      | pending c j =>
        by_cases dead : r = c.receiver
        · subst r
          simp only [↓reduceIte] at out
          obtain ⟨_, _, pos⟩ := at_index out
          exact pending_drop pair other pos
        · simp [dead] at out
          subst h
          obtain ⟨_, k, idx, _⟩ := phase
          rw [← (vs.remove_role tail).1] at idx
          obtain ⟨_, _, pos⟩ := label_at (gs := .cons l sorts b hs) idx
          exact pending_keep pair pos

  theorem survives_rest {d : Nat} {q : Bool} {gs hs : Menu n Label SortName d}
      (shape : MenuShape R f q gs) (valid : ValidMenu gs) (unreliable : ¬ R r)
      (live : f i = false) (other : i ≠ r) (removed : removeRest f r gs = some hs) :
      SurvivesMenu i gs hs := by
    cases gs with
    | nil => cases removed; exact .nil
    | cons l sorts a gs =>
      simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at removed
      obtain ⟨_, first, _, tail, rfl⟩ := removed
      obtain ⟨va, vs⟩ := valid_cons.mp valid
      exact .cons (survives_removal shape.2.1 va unreliable live other first)
        (survives_rest shape.2.2 vs unreliable live other tail)
end

end Mpst.CrashStop.Async.Protocol.Committed
