import Mpst.Silent.Local

namespace Mpst.Silent
open Scoped

abbrev Protocol (R L S : Type) := Global R L S 0
abbrev Menu (R L S : Type) := Branches (Channel R) L S 0

variable {R L S : Type} {g h : Protocol R L S} {c : Channel R} {bs : Menu R L S}
  {r : R} {a : Communication R L S}

inductive Head : Protocol R L S → Channel R → Menu R L S → Prop where
  | branch {g : Protocol R L S} {c : Channel R} : Term.Exposes g (.branch c l s f rest) → Head g c (.cons l s f rest)

theorem Head.unique {d ds} (x : Head g c bs) (y : Head g d ds) : c = d ∧ bs = ds := by
  cases x with | branch e =>
    cases y with | branch f =>
      cases e.unique f
      exact ⟨rfl, rfl⟩

def Outside (r : R) (c : Channel R) := r ≠ c.sender ∧ r ≠ c.receiver

def Single (bs : Menu R L S) := ∃ l s g, bs = .cons l s g .nil

/-- A role occurs at finite depth in the unfolded protocol. -/
inductive Occurs (r : R) : Protocol R L S → Prop where
  | here {g : Protocol R L S} {c : Channel R} {bs : Menu R L S} : Head g c bs → ¬ Outside r c → Occurs r g
  | later {g h : Protocol R L S} {c : Channel R} {bs : Menu R L S} : Head g c bs → Branches.Selects l s h bs → Occurs r h → Occurs r g

def wrap (c : Channel R) (l : L) (s : List S) (g : Protocol R L S) : Protocol R L S :=
  .branch c l s g .nil

/-- The thesis singleton commuting rule, with leading μ exposed in Head. -/
inductive Step (a : Communication R L S) : Protocol R L S → Protocol R L S → Prop where
  | select {g h : Protocol R L S} {c : Channel R} {bs : Menu R L S} : Head g c bs → a.sender = c.sender → a.receiver = c.receiver →
      Branches.Selects a.label a.payloads h bs → Step a g h
  | commute {g h : Protocol R L S} {c : Channel R} : Head g c (.cons l s f .nil) → Outside a.sender c → Outside a.receiver c →
      Step a f h → Step a g (wrap c l s h)

theorem singleton {G : Type} {l k : L} {s t : List S} {x y : Term G L S 0}
    (sel : Branches.Selects l s x (.cons k t y .nil)) : l = k ∧ s = t ∧ x = y := by
  cases sel with
  | here => exact ⟨rfl, rfl, rfl⟩
  | there bad => cases bad

theorem Step.occurs (step : Step a g h) (active : r = a.sender ∨ r = a.receiver) :
    Occurs r g := by
  induction step with
  | select head p q _ =>
    apply Occurs.here head
    rw [p,q] at active
    exact fun out => active.elim out.1 out.2
  | commute head _ _ _ ih => exact .later head .here ih

theorem Step.before (step : Step a g h) (o : Occurs r h) : Occurs r g := by
  induction step with
  | select head _ _ sel => exact .later head sel o
  | commute head _ _ _ ih =>
    cases o with
    | here hd active =>
      obtain ⟨rfl, _⟩ := hd.unique (.branch .branch)
      exact .here head active
    | later hd sel more =>
      obtain ⟨rfl, rfl⟩ := hd.unique (.branch .branch)
      obtain ⟨_, _, rfl⟩ := singleton sel
      exact .later head .here (ih more)

end Mpst.Silent
