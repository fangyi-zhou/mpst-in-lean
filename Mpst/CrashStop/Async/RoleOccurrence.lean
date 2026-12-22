import Mpst.CrashStop.Async.ShapePreservation
import Mpst.Scoped.Guards

namespace Mpst.CrashStop.Async.Protocol.Committed
open Scoped.Async (At)
variable {n d : Nat} {L S : Type} {r p : Fin n} {f : Failed n} {R : Fin n → Prop}
  {e : Action n L S}

/-- Definition 4.1 and Remark 4.2. In transit only the receiver counts
    at this prefix. All continuations contribute, including unselected ones. -/
def skips (p : Fin n) : Scoped.Async.Phase (Fin n) → Prop
  | .ready c => p ≠ c.sender ∧ p ≠ c.receiver
  | .pending c _ => p ≠ c.receiver

def OccursIn (p : Fin n) (g : Runtime n L S d) := ¬ g.AllGuards (skips p)

private theorem atIndex_absent {gs : Menu n L S d} {g : Runtime n L S d} {j}
    (idx : atIndex j gs = some g) (off : gs.AllGuards (skips p)) : g.AllGuards (skips p) := by
  cases gs with
  | nil => simp [atIndex] at idx
  | cons _ _ _ rest =>
    cases j with
    | zero => cases idx; exact off.1
    | succ j => exact atIndex_absent (gs := rest) (j := j) idx off.2

private theorem child_absent {gs : Menu n L S d} {g : Runtime n L S d} {j l args}
    (pos : At l args g j gs) (off : gs.AllGuards (skips p)) : g.AllGuards (skips p) := by
  induction pos with
  | here => exact off.1
  | there _ ih => exact ih off.2

mutual
  private theorem removal_absent {d} {g h : Runtime n L S d}
      (cut : remove f r g = some h) (off : g.AllGuards (skips p)) :
      h.AllGuards (skips p) := by
    cases g with
    | «end» | var => cases cut; trivial
    | mu body =>
      cases eq : remove f r body with
      | none => simp [remove,eq] at cut
      | some u =>
        simp [remove,eq] at cut
        subst h
        unfold collapse
        split
        · exact removal_absent (g := body) (h := u) eq off
        · trivial
    | branch phase l args g gs =>
      cases eq : remove f r g with
      | none => simp [remove,eq] at cut
      | some u =>
        cases tail : removeRest f r gs with
        | none => simp [remove,eq,tail] at cut
        | some us =>
          have all : (Scoped.Branches.cons l args u us).AllGuards (skips p) :=
            ⟨removal_absent eq off.2.1,removal_menu_absent tail off.2.2⟩
          simp [remove,eq,tail] at cut
          cases phase with
          | ready c =>
            by_cases who : r = c.sender
            · cases recov : recoveryIndex (.cons l args u us) with
              | none => simp [who,recov] at cut
              | some j =>
                cases alive : f c.receiver <;> simp [who,recov,alive] at cut
                · subst h; exact ⟨off.1.2,all⟩
                · exact atIndex_absent cut all
            · simp [who] at cut
              subst h; exact ⟨off.1,all⟩
          | pending c j =>
            by_cases who : r = c.receiver <;> simp [who] at cut
            · exact atIndex_absent cut all
            · subst h; exact ⟨off.1,all⟩

  private theorem removal_menu_absent {d} {gs hs : Menu n L S d}
      (cut : removeRest f r gs = some hs) (off : gs.AllGuards (skips p)) :
      hs.AllGuards (skips p) := by
    cases gs with
    | nil => cases cut; trivial
    | cons l args g gs =>
      cases eq : remove f r g with
      | none => simp [removeRest,eq] at cut
      | some u =>
        cases tail : removeRest f r gs with
        | none => simp [removeRest,eq,tail] at cut
        | some us =>
          simp [removeRest,eq,tail] at cut
          subst hs
          exact ⟨removal_absent eq off.1,removal_menu_absent tail off.2⟩
end

variable {g h : Runtime n L S 0}

private theorem move_absent (move : Move .selectedOnly R f e g h)
    (off : g.AllGuards (skips p)) : h.AllGuards (skips p) := by
  induction move using Move.rec
      (motive_2 := fun _ gs hs _ => gs.AllGuards (skips p) → hs.AllGuards (skips p))
      (motive_3 := fun _ _ gs hs _ => gs.AllGuards (skips p) → hs.AllGuards (skips p)) with
  | send => exact ⟨off.1.2,off.2⟩
  | loss _ pos | recv pos | detect _ pos => exact child_absent pos off.2
  | crash _ _ _ _ cut => exact removal_absent cut off
  | unfold _ ih => exact ih off.unfold
  | ready _ _ _ ih | selected _ _ _ ih => exact ⟨off.1,ih off.2⟩
  | pending _ bad => cases bad
  | nil => trivial
  | cons _ _ a b => rename_i h; exact ⟨a h.1,b h.2⟩
  | here _ ih => rename_i h; exact ⟨ih h.1,h.2⟩
  | there _ ih => rename_i h; exact ⟨h.1,ih h.2⟩

theorem Reduces.occurs (step : Reduces R f e g h) (present : OccursIn p h) : OccursIn p g := by
  intro off
  apply present
  cases step with
  | action _ _ move => exact move_absent move off
  | failure _ _ _ cut => exact removal_absent cut off

end Mpst.CrashStop.Async.Protocol.Committed
