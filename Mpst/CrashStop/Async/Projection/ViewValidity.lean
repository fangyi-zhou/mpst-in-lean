import Mpst.CrashStop.Async.Removal.SyntaxPreservation
import Mpst.CrashStop.Async.Projection.SemanticProjection

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial initialAlternatives)
open Scoped (Branches)
variable {n d : Nat} {Label SortName : Type} [DecidableEq Label]
  {R : Fin n → Prop} {f : Failed n} {q : Bool}

private theorem filtered (vs : Choices n Label SortName d)
    (valid : ValidMenu (initialAlternatives vs)) :
    ValidMenu (initialAlternatives (dataOnly vs)) ∧
    (initialAlternatives (dataOnly vs)).labels =
      (initialAlternatives vs).labels.filter Option.isSome := by
  cases vs with
  | nil => exact ⟨valid, rfl⟩
  | cons l args a rest =>
    obtain ⟨head, tail⟩ := valid_cons.mp valid
    obtain ⟨ok, eq⟩ := filtered rest tail
    cases l with
    | none => exact ⟨ok, eq⟩
    | some k => exact ⟨valid_cons.mpr ⟨head, ok⟩, congrArg (List.cons (some k)) eq⟩

private def Viewed (r : Fin n) (g : Runtime n Label SortName d) :=
  ∃ u v, focus r g = some u ∧ view r u = some v ∧ Valid (initial v) ∧
    ∀ i, returnsTo i (initial v) = returnsTo i u

private def ViewedMenu (r : Fin n) (gs : Menu n Label SortName d) :=
  (∃ us vs, focusRest r gs = some us ∧ viewRest r us = some vs ∧
    ValidMenu (initialAlternatives vs) ∧ (initialAlternatives vs).labels = gs.labels) ∧
  ∀ j k, gs.labels[j]? = some k → ∃ g, focusAt r j gs = focus r g ∧ Viewed r g

private theorem sender_offer {vs : Choices n Label SortName d}
    (c : Scoped.Channel (Fin n)) (ok : ValidMenu (initialAlternatives vs))
    (nd : (initialAlternatives vs).labels.Nodup)
    (data : (initialAlternatives vs).labels.any Option.isSome) :
    ∃ v, offer c (dataOnly vs) = some v ∧ Valid (initial v) ∧
      ∀ i, returnsTo i (initial v) = false := by
  obtain ⟨filteredOK, eq⟩ := filtered vs ok
  have unique := nd.filter Option.isSome
  rw [← eq] at unique
  cases dataEq : dataOnly vs with
  | nil =>
    rw [dataEq] at eq
    obtain ⟨l, mem, someL⟩ := List.any_eq_true.mp data
    have h := List.mem_filter.mpr ⟨mem, someL⟩
    rw [← eq] at h
    contradiction
  | cons l args a rest =>
    rw [dataEq] at unique filteredOK
    exact ⟨_, rfl, valid_branch.mpr ⟨unique, valid_cons.mp filteredOK⟩, fun _ => rfl⟩

mutual
  private theorem viewed (r : Fin n) {q : Bool} {d : Nat} {g : Runtime n Label SortName d}
      (shape : Shape R f q g) (valid : Valid g) : Viewed r g := by
    cases g with
    | «end» => exact ⟨.end, .end, rfl, rfl, valid, fun _ => rfl⟩
    | var i => exact ⟨.var i, .var i, rfl, rfl, valid, fun _ => rfl⟩
    | mu body =>
      obtain ⟨ok, guard⟩ := valid_mu.mp valid
      obtain ⟨u, v, fu, vv, good, ret⟩ := viewed r (g := body) (q := true) shape ok
      cases back : returnsTo 0 u with
      | true =>
        exact ⟨.end, .end, by simp [focus, fu, rebind, guard, back], rfl,
          ⟨rfl, rfl⟩, fun _ => rfl⟩
      | false =>
        exact ⟨.mu u, .mu v, by simp [focus, fu, rebind, back], by simp [view, vv],
          valid_mu.mpr ⟨good, (ret 0).trans back⟩, fun i => ret i.succ⟩
    | branch p l args a gs =>
      obtain ⟨phase, _, sa, ss⟩ := shape
      obtain ⟨nd, va, vs⟩ := valid_branch.mp valid
      have first := viewed r sa va
      obtain ⟨⟨us, ws, fus, vws, good, eq⟩, pick⟩ := viewed_menu r ss vs
      obtain ⟨u, w, fu, vw, ok, ret⟩ := first
      rw [← eq] at nd
      cases p with
      | ready c =>
        refine ⟨.branch (.ready c) l args u us, ?_⟩
        by_cases sender : r = c.sender
        · subst r
          have data := phase.2.2
          rw [← eq] at data
          obtain ⟨v, offerEq, result, off⟩ := sender_offer (vs := .cons l args w ws) c
            (valid_cons.mpr ⟨ok, good⟩) nd data
          exact ⟨v, by simp [focus, fu, fus], by simp [view, vw, vws, offerEq], result, off⟩
        · exact ⟨.branch c l args w ws, by simp [focus, fu, fus],
            by simp [view, vw, vws, sender, offer], valid_branch.mpr ⟨nd, ok, good⟩, fun _ => rfl⟩
      | pending c j =>
        by_cases receiver : r = c.receiver
        · subst r
          have sender := c.distinct.symm
          exact ⟨.branch (.pending c j) l args u us, .branch c l args w ws,
            by simp [focus, fu, fus], by simp [view, vw, vws, sender, offer],
            valid_branch.mpr ⟨nd, ok, good⟩, fun _ => rfl⟩
        · obtain ⟨k, idx, _⟩ := phase.2
          cases j with
          | zero => exact ⟨u, w, by simp [focus, receiver, fu], vw, ok, ret⟩
          | succ i =>
            obtain ⟨_, sel, x, y, fx, vy, validY, same⟩ := pick i k idx
            exact ⟨x, y, by simp [focus, receiver, sel, fx], vy, validY, same⟩

  private theorem viewed_menu (r : Fin n) {q : Bool} {d : Nat} {gs : Menu n Label SortName d}
      (shape : MenuShape R f q gs) (valid : ValidMenu gs) : ViewedMenu r gs := by
    cases gs with
    | nil => exact ⟨⟨.nil, .nil, rfl, rfl, valid, rfl⟩, by simp [Branches.labels]⟩
    | cons l args a gs =>
      obtain ⟨_, sa, ss⟩ := shape
      obtain ⟨va, vs⟩ := valid_cons.mp valid
      have first := viewed r sa va
      obtain ⟨⟨us, ws, fus, vws, good, eq⟩, pick⟩ := viewed_menu r ss vs
      refine ⟨?_, ?_⟩
      · obtain ⟨u, w, fu, vw, ok, _⟩ := first
        exact ⟨.cons l args u us, .cons l args w ws, by simp [focusRest, fu, fus],
          by simp [viewRest, vw, vws], valid_cons.mpr ⟨ok, good⟩, congrArg (List.cons l) eq⟩
      · intro j k idx
        cases j with
        | zero => exact ⟨a, rfl, first⟩
        | succ i => exact pick i k idx
end

theorem Shape.visible {g : Runtime n Label SortName 0} (shape : Shape R f q g)
    (valid : Valid g) (r : Fin n) :
    ∃ v, Committed.visible r g = some v ∧ v.guarded ∧ v.distinctLabels := by
  obtain ⟨_, v, fu, vv, ok, _⟩ := viewed r shape valid
  exact ⟨v, by simp [Committed.visible, fu, vv], valid_initial.mp ok⟩

theorem Shape.validView {g : Runtime n Label SortName 0} (shape : Shape R f q g)
    (valid : Valid g) (r : Fin n) : ValidView r g := by
  obtain ⟨v, eq, ok⟩ := shape.visible valid r
  intro w seen
  rw [eq] at seen
  cases seen
  exact ok

end Mpst.CrashStop.Async.Protocol.Committed
