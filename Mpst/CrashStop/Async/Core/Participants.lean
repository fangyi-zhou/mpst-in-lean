import Mpst.CrashStop.Async.Removal.ShapePreservation

namespace Mpst.CrashStop.Async.Protocol.Committed
open Scoped.Async.Association
open Scoped.Async (At)
variable {n d : Nat} {L S : Type} {r p : Fin n} {f : Failed n} {R : Fin n → Prop}
  {e : Action n L S}

private def Keeps (p : Fin n) (gs hs : Menu n L S d) : Prop :=
  (hasParticipantIn p gs = false → hasParticipantIn p hs = false) ∧
  ∀ j, hasParticipantAt p j gs = false → hasParticipantAt p j hs = false

private theorem keepSame (p : Fin n) (gs : Menu n L S d) : Keeps p gs gs :=
  ⟨id,fun _ => id⟩

private theorem keepCons {gs hs : Menu n L S d} {g h : Runtime n L S d} {l args}
    (head : hasParticipant p g = false → hasParticipant p h = false) (tail : Keeps p gs hs) :
    Keeps p (.cons l args g gs) (.cons l args h hs) := by
  constructor
  · intro off
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp off
    exact Bool.or_eq_false_iff.mpr ⟨head a,tail.1 b⟩
  · intro j
    cases j with
    | zero => exact head
    | succ j => exact tail.2 j

private theorem allOff {gs : Menu n L S d} (off : hasParticipantIn p gs = false) (j : Nat) :
    hasParticipantAt p j gs = false := by
  induction gs using Scoped.Branches.rec (motive_1 := fun _ _ => True) generalizing j with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp off
    cases j with
    | zero => exact a
    | succ j => exact ih b j
  | _ => trivial

private theorem childOff {gs : Menu n L S d} {g : Runtime n L S d} {j l args}
    (pos : At l args g j gs) (off : hasParticipantAt p j gs = false) :
    hasParticipant p g = false := by
  induction pos with
  | here => exact off
  | there _ ih => exact ih off

private theorem selectedOff {gs : Menu n L S d} {g : Runtime n L S d} {j}
    (idx : atIndex j gs = some g) (off : hasParticipantAt p j gs = false) :
    hasParticipant p g = false := by
  obtain ⟨_, _, pos⟩ := at_of_index idx
  exact childOff pos off

mutual
  private theorem removedOff {d} {g h : Runtime n L S d}
      (cut : remove f r g = some h) (off : hasParticipant p g = false) :
      hasParticipant p h = false := by
    cases g with
    | «end» | var => cases cut; rfl
    | mu body =>
      obtain ⟨u, eq, rfl⟩ := remove_mu_inv cut
      unfold collapse
      split
      · exact removedOff (g := body) (h := u) eq off
      · rfl
    | branch phase l args g gs =>
      simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at cut
      obtain ⟨u, eq, us, tail, cut⟩ := cut
      have keep : Keeps p (.cons l args g gs) (.cons l args u us) :=
        keepCons (removedOff eq) (removedMenu tail)
      cases phase with
      | ready c =>
        rw [hasParticipant_ready, Bool.or_eq_false_iff] at off
        have all := keep.1 off.2
        by_cases who : r = c.sender
        · simp only [who, ↓reduceIte, Option.bind_eq_some_iff] at cut
          obtain ⟨j, _, result⟩ := cut
          split at result
          · exact selectedOff result (allOff all j)
          · cases result
            rw [hasParticipant_pending]
            exact Bool.or_eq_false_iff.mpr ⟨off.1, allOff all j⟩
        · simp [who] at cut
          subst h
          rw [hasParticipant_ready]
          exact Bool.or_eq_false_iff.mpr ⟨off.1,all⟩
      | pending c j =>
        rw [hasParticipant_pending, Bool.or_eq_false_iff] at off
        have sel := keep.2 j off.2
        by_cases who : r = c.receiver <;> simp [who] at cut
        · exact selectedOff cut sel
        · subst h
          rw [hasParticipant_pending]
          exact Bool.or_eq_false_iff.mpr ⟨off.1,sel⟩

  private theorem removedMenu {d} {gs hs : Menu n L S d}
      (cut : removeRest f r gs = some hs) : Keeps p gs hs := by
    cases gs with
    | nil => cases cut; exact keepSame _ _
    | cons =>
      obtain ⟨_, eq, _, tail, rfl⟩ := remove_cons_inv cut
      exact keepCons (removedOff eq) (removedMenu tail)
end

variable {g h : Runtime n L S 0}

private theorem moveOff (move : Move .selectedOnly R f e g h)
    (off : hasParticipant p g = false) : hasParticipant p h = false := by
  induction move using Move.rec
      (motive_2 := fun _ gs hs _ => Keeps p gs hs)
      (motive_3 := fun _ _ gs hs _ => Keeps p gs hs) with
  | send =>
    rw [hasParticipant_ready,Bool.or_eq_false_iff] at off
    rw [hasParticipant_pending]
    exact Bool.or_eq_false_iff.mpr ⟨off.1,allOff off.2 _⟩
  | loss _ pos =>
    rw [hasParticipant_ready,Bool.or_eq_false_iff] at off
    exact childOff pos (allOff off.2 _)
  | recv pos | detect _ pos =>
    rw [hasParticipant_pending,Bool.or_eq_false_iff] at off
    exact childOff pos off.2
  | crash _ _ _ _ cut => exact removedOff cut off
  | unfold _ ih => exact ih (by rw [hasParticipant_unfold]; exact off)
  | ready _ _ _ ih =>
    rw [hasParticipant_ready,Bool.or_eq_false_iff] at off
    rw [hasParticipant_ready]
    exact Bool.or_eq_false_iff.mpr ⟨off.1,ih.1 off.2⟩
  | pending _ bad => cases bad
  | selected _ _ _ ih =>
    rw [hasParticipant_pending,Bool.or_eq_false_iff] at off
    rw [hasParticipant_pending]
    exact Bool.or_eq_false_iff.mpr ⟨off.1,ih.2 _ off.2⟩
  | nil => exact keepSame _ _
  | cons _ _ a b => exact keepCons a b
  | here _ ih => exact keepCons ih (keepSame _ _)
  | there _ ih => exact keepCons id ih

/-- Neither unfolding nor role removal nor committing a branch can
    introduce a participant absent from the retained syntax. -/
theorem Reduces.participant (step : Reduces R f e g h) (present : hasParticipant p h) :
    hasParticipant p g := by
  apply Bool.eq_true_of_ne_false
  intro off
  have gone : hasParticipant p h = false := by
    cases step with
    | action _ _ move => exact moveOff move off
    | failure _ _ _ cut => exact removedOff cut off
  rw [gone] at present
  contradiction

end Mpst.CrashStop.Async.Protocol.Committed
