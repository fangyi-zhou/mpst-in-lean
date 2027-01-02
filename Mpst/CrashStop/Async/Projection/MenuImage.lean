import Mpst.CrashStop.Async.Projection.OpenView

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial initialAlternatives At)
open Scoped.Local (Alternative)
open Scoped (Branches)
variable {n : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}

/-- A sender sees only data labels. Other roles see the whole menu. -/
def Kept (r : Fin n) (c : Scoped.Channel (Fin n)) (k : Option Label) :=
  r = c.sender → k.isSome = true

def MenuImage (r : Fin n) (c : Scoped.Channel (Fin n)) (gs hs : Menu n Label SortName 0) :=
  ∀ k args t, (⟨k, args, t⟩ : Alternative _ _ _) ∈ hs.alternatives ↔
    Kept r c k ∧ ∃ g v, (⟨k, args, g⟩ : Alternative _ _ _) ∈ gs.alternatives ∧
      visible r g = some v ∧ initial v = t

private theorem image_rest {gs us : Menu n Label SortName 0} {vs : Choices n Label SortName 0}
    (fu : focusRest r gs = some us) (vv : viewRest r us = some vs)
    (k : Option Label) (args : List SortName) (t : Runtime n Label SortName 0) :
    (⟨k, args, t⟩ : Alternative _ _ _) ∈ (initialAlternatives vs).alternatives ↔
      ∃ g v, (⟨k, args, g⟩ : Alternative _ _ _) ∈ gs.alternatives ∧
        visible r g = some v ∧ initial v = t := by
  cases gs with
  | nil =>
    cases fu; cases vv
    simp [initialAlternatives, Branches.alternatives]
  | cons l sorts a rest =>
    simp only [focusRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at fu
    obtain ⟨_, fa, _, fs, rfl⟩ := fu
    simp only [viewRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at vv
    obtain ⟨v, va, _, vs, rfl⟩ := vv
    have eq : visible r a = some v := by simp [visible, fa, va]
    simp only [initialAlternatives, Branches.alternatives, List.mem_cons, Alternative.mk.injEq,
      image_rest fs vs]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | tail)
      · exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩, eq, rfl⟩
      · obtain ⟨b, w, mem, seen, same⟩ := tail
        exact ⟨b, w, .inr mem, seen, same⟩
    · rintro ⟨b, w, (⟨rfl, rfl, rfl⟩ | mem), seen, same⟩
      · left; grind
      · exact .inr ⟨b, w, mem, seen, same⟩

private theorem filtered_mem (vs : Choices n Label SortName 0)
    (k : Option Label) (args : List SortName) (t : Runtime n Label SortName 0) :
    (⟨k, args, t⟩ : Alternative _ _ _) ∈ (initialAlternatives (dataOnly vs)).alternatives ↔
      k.isSome ∧ (⟨k, args, t⟩ : Alternative _ _ _) ∈ (initialAlternatives vs).alternatives := by
  cases vs with
  | nil => simp [dataOnly, initialAlternatives, Branches.alternatives]
  | cons l sorts a rest =>
    cases l <;> simp only [dataOnly, initialAlternatives, Branches.alternatives,
      List.mem_cons, Alternative.mk.injEq, filtered_mem rest] <;> grind

theorem ready_image {v} (seen : visible r (.branch (.ready c) l sorts g gs) = some v) :
    ∃ k args a rest, initial v = .branch (.ready c) k args a rest ∧
      MenuImage r c (.cons l sorts g gs) (.cons k args a rest) := by
  simp only [visible, focus, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at seen
  obtain ⟨_, ⟨u, fu, us, fus, rfl⟩, vv⟩ := seen
  simp only [view, Option.bind_eq_bind, Option.bind_eq_some_iff] at vv
  obtain ⟨w, vw, ws, vws, offered⟩ := vv
  have focuses : focusRest r (.cons l sorts g gs) = some (.cons l sorts u us) := by
    simp [focusRest, fu, fus]
  have views : viewRest r (.cons l sorts u us) = some (.cons l sorts w ws) := by
    simp [viewRest, vw, vws]
  generalize vsEq : (if r = c.sender then dataOnly (.cons l sorts w ws)
    else Branches.cons l sorts w ws) = vs at offered
  cases vs with
  | nil => cases offered
  | cons k args a rest =>
    cases offered
    refine ⟨_, _, _, _, rfl, ?_⟩
    intro m payload t
    change _ ∈ (initialAlternatives (.cons k args a rest)).alternatives ↔ _
    rw [← vsEq, ← image_rest focuses views]
    split
    · rename_i eq
      rw [filtered_mem]
      simp [Kept, eq]
    · rename_i ne
      simp [Kept, ne]

theorem visible_pending (other : r ≠ c.receiver)
    (pos : At k args h j (.cons l sorts g gs)) :
    visible r (.branch (.pending c j) l sorts g gs) = visible r h := by
  cases pos with
  | here => simp [visible, focus, other]
  | there pos => simp [visible, focus, other, focusAt_eq pos]

theorem visible_receiver :
    visible c.receiver (.branch (.pending c j) l sorts g gs) =
      visible c.receiver (.branch (.ready c) l sorts g gs) := by
  simp only [visible, focus, ↓reduceIte]
  cases focus c.receiver g <;> cases focusRest c.receiver gs <;>
    simp [view, c.distinct.symm]

end Mpst.CrashStop.Async.Protocol.Committed
