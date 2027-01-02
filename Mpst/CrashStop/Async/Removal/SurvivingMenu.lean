import Mpst.CrashStop.Async.Removal.SurvivingBinder

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial initialAlternatives At)
open Scoped (Term Branches)
variable {n d : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}
  {g h a b : Runtime n Label SortName d} {gs hs : Menu n Label SortName d}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}

def SurvivesMenu (r : Fin n) (gs hs : Menu n Label SortName d) :=
  ∃ us vs ws zs, focusRest r gs = some us ∧ viewRest r us = some vs ∧
    focusRest r hs = some ws ∧ viewRest r ws = some zs ∧
    vs.labels = gs.labels ∧
    PruneMenu r (initialAlternatives vs) (initialAlternatives zs) ∧
    PruneMenu r (initialAlternatives (dataOnly vs)) (initialAlternatives (dataOnly zs)) ∧
    ∀ ⦃k args b j⦄, At k args b j hs → ∃ a t u,
      At k args a j gs ∧ At k args t j (initialAlternatives vs) ∧ Sees r a t ∧ Sees r b u ∧ Prune r t u

theorem SurvivesMenu.nil : SurvivesMenu r (.nil : Menu n Label SortName d) .nil :=
  ⟨.nil, .nil, .nil, .nil, rfl, rfl, rfl, rfl, rfl, .nil, .nil, by intros; contradiction⟩

theorem SurvivesMenu.cons (head : Survives r g h) (tail : SurvivesMenu r gs hs) :
    SurvivesMenu r (.cons l sorts g gs) (.cons l sorts h hs) := by
  obtain ⟨_, _, left, right, cut⟩ := head
  obtain ⟨u, v, fu, vv, rfl, eq⟩ := left
  obtain ⟨w, z, fw, vz, rfl, same⟩ := right
  obtain ⟨us, vs, ws, zs, fus, vvs, fws, vzs, labels, cuts, filtered, atPos⟩ := tail
  refine ⟨.cons l sorts u us, .cons l sorts v vs, .cons l sorts w ws, .cons l sorts z zs,
    by simp [focusRest, fu, fus], by simp [viewRest, vv, vvs],
    by simp [focusRest, fw, fws], by simp [viewRest, vz, vzs],
    congrArg (List.cons l) labels, .cons cut cuts, ?_, ?_⟩
  · cases l with
    | none => exact filtered
    | some => exact .cons cut filtered
  · intro k args b j pos
    cases pos with
    | here =>
      exact ⟨_, _, _, .here, .here, ⟨_, _, fu, vv, rfl, eq⟩, ⟨_, _, fw, vz, rfl, same⟩, cut⟩
    | there p =>
      obtain ⟨_, _, _, prev, atT, rest⟩ := atPos p
      exact ⟨_, _, _, .there prev, .there atT, rest⟩

private theorem ready_view {us : Menu n Label SortName d} {vs : Choices n Label SortName d}
    {v : Global n Label SortName d}
    (fu : focusRest r (.cons l sorts g gs) = some us) (vv : viewRest r us = some vs)
    (eq : offer c (if r = c.sender then dataOnly vs else vs) = some v) :
    Sees r (.branch (.ready c) l sorts g gs) (initial v) := by
  simp only [focusRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at fu
  obtain ⟨u, first, tail, rest, rfl⟩ := fu
  simp only [viewRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at vv
  obtain ⟨w, seen, ws, more, rfl⟩ := vv
  refine ⟨.branch (.ready c) l sorts u tail, v, by simp [focus, first, rest],
    by simpa [view, seen, more] using eq, rfl, ?_⟩
  generalize (if r = c.sender then dataOnly (Branches.cons l sorts w ws)
    else Branches.cons l sorts w ws) = choices at eq
  cases choices <;> cases eq
  exact fun _ => rfl

private theorem data_nonempty {vs : Choices n Label SortName d}
    (data : vs.labels.any Option.isSome) : dataOnly vs ≠ .nil := by
  cases vs with
  | nil => cases data
  | cons l _ _ rest =>
    cases l with
    | none => exact data_nonempty (vs := rest) data
    | some => simp [dataOnly]

theorem SurvivesMenu.ready (pair : SurvivesMenu r (.cons l sorts g gs) (.cons l sorts h hs))
    (data : r = c.sender → (l :: gs.labels).any Option.isSome) :
    Survives r (.branch (.ready c) l sorts g gs) (.branch (.ready c) l sorts h hs) := by
  obtain ⟨us, vs, ws, zs, fu, vv, fw, vz, labels, cuts, filtered, _⟩ := pair
  let choose := fun (xs : Choices n Label SortName d) => if r = c.sender then dataOnly xs else xs
  have nonempty : choose vs ≠ .nil := by
    unfold choose
    split
    · rename_i sender
      exact data_nonempty (by rw [labels]; exact data sender)
    · intro empty; subst vs; cases labels
  have aligned : PruneMenu r (initialAlternatives (choose vs)) (initialAlternatives (choose zs)) := by
    unfold choose; split <;> assumption
  cases left : choose vs with
  | nil => contradiction
  | cons m payload t ts =>
    cases right : choose zs with
    | nil => rw [left, right] at aligned; cases aligned
    | cons k args u rest =>
      rw [left, right] at aligned
      simp only [initialAlternatives] at aligned
      cases aligned with
      | cons head tail =>
        exact ⟨_, _, ready_view (c := c) fu vv (show offer c (choose vs) = some (.branch c m payload t ts) by rw [left]; rfl),
          ready_view (c := c) fw vz (show offer c (choose zs) = some (.branch c m payload u rest) by rw [right]; rfl),
          .keep head tail⟩

theorem sees_receiver :
    Sees c.receiver (.branch (.pending c j) l sorts g gs) a ↔
      Sees c.receiver (.branch (.ready c) l sorts g gs) a := by
  simp only [Sees, focus, ↓reduceIte]
  cases focus c.receiver g <;> cases focusRest c.receiver gs <;>
    simp [view, c.distinct.symm, returnsTo]

theorem sees_selected (dst : r ≠ c.receiver) (pos : At k args h j (.cons l sorts g gs)) :
    Sees r (.branch (.pending c j) l sorts g gs) a ↔ Sees r h a := by
  cases pos with
  | here => simp [Sees, focus, dst]
  | there pos => simp [Sees, focus, dst, focusAt_eq pos]

theorem SurvivesMenu.skip (pair : SurvivesMenu r (.cons l sorts g gs) hs)
    (src : r ≠ c.sender) (dst : r ≠ c.receiver) (pos : At k args b j hs) :
    Survives r (.branch (.ready c) l sorts g gs) b := by
  obtain ⟨us, vs, _, _, fu, vv, _, _, labels, _, _, pick⟩ := pair
  obtain ⟨_, _, _, _, atT, _, seen, cut⟩ := pick pos
  cases vs with
  | nil => cases atT
  | cons m payload t ts =>
    have eq : offer c (if r = c.sender then dataOnly (Branches.cons m payload t ts)
        else Branches.cons m payload t ts) = some (.branch c m payload t ts) := by simp [src, offer]
    exact ⟨_, _, ready_view fu vv eq, seen, .skip src dst atT cut⟩

end Mpst.CrashStop.Async.Protocol.Committed
