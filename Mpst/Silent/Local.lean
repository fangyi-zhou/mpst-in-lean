import Mpst.Scoped.Syntax.Reduction
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Silent
open Scoped

inductive Guard (R : Type) where
  /-- At role p, sending to q is q ⊕ and receiving from q is q &. -/
  | act (dir : Direction) (peer : R)
  /-- The silent sum ∑ in Chapter 3, Figure 3.6. -/
  | sum
  deriving DecidableEq, Repr

abbrev Endpoint (R L S : Type) := Term (Guard R) L S 0
abbrev Network (R L S : Type) := R → Endpoint R L S

variable {R L S : Type}
local notation "E" => Endpoint R L S
local notation "A" => Communication R L S

/-- A silent prefix retains the original branch label and payload signature.
    Leading recursion binders are exposed by finite unfolding. -/
inductive SilentStep : E → E → Prop where
  | skip : Term.Exposes x (.branch .sum l s first rest) →
      Branches.Selects k sorts y (.cons l s first rest) → SilentStep x y

scoped infix:50 " ⇝ " => SilentStep

/-- No trailing silent steps. In particular a choice in the continuation
    cannot be resolved by the preceding rendezvous. -/
inductive Visible (d : Direction) (p : R) (k : L) (sorts : List S) : E → E → Prop where
  | act : Term.Exposes x (.branch (.act d p) l s first rest) →
      Branches.Selects k sorts y (.cons l s first rest) → Visible d p k sorts x y
  | pre : (x ⇝ z) → Visible d p k sorts z y → Visible d p k sorts x y

/-- Both endpoints resolve their own silent prefixes as part of one rendezvous. -/
structure Sync (a : A) (x y : Network R L S) : Prop where
  send : Visible .send a.receiver a.label a.payloads (x a.sender) (y a.sender)
  recv : Visible .receive a.sender a.label a.payloads (x a.receiver) (y a.receiver)
  idle : ∀ r, r ≠ a.sender → r ≠ a.receiver → y r = x r

variable {x y z : Endpoint R L S} {d : Direction} {p : R} {k : L} {s : List S}

theorem Visible.at_end (h : Visible d p k s x y) (e : Term.Exposes x .end) : False := by
  cases h with
  | act a _ => cases e.unique a
  | pre t _ => cases t with | skip a _ => cases e.unique a

theorem Visible.at_act {d' p' l sorts first rest} (h : Visible d p k s x y)
    (e : Term.Exposes x (.branch (.act d' p') l sorts first rest)) :
    d = d' ∧ p = p' ∧ Branches.Selects k s y (.cons l sorts first rest) := by
  cases h with
  | act a sel => cases e.unique a; exact ⟨rfl, rfl, sel⟩
  | pre t _ => cases t with | skip a _ => cases e.unique a

theorem Visible.at_sum {l sorts first rest} (h : Visible d p k s x y)
    (e : Term.Exposes x (.branch .sum l sorts first rest)) :
    ∃ i t z, Branches.Selects i t z (.cons l sorts first rest) ∧ Visible d p k s z y := by
  cases h with
  | act a _ => cases e.unique a
  | pre t v => cases t with | skip a sel => cases e.unique a; exact ⟨_, _, _, sel, v⟩

/-- Compatibility observed through any number of silent prefixes. -/
def Compatible (x y : Endpoint R L S) : Prop :=
  ∀ {d p l s u d' p' k t v}, Visible d p l s x u → Visible d' p' k t y v →
    d = .receive ∧ d' = .receive ∧ p = p' ∧ l ≠ k

theorem Compatible.unique (c : Compatible x y)
    (a : Visible d p k s x z) (b : Visible d p k s y w) : False :=
  (c a b).2.2.2 rfl

end Mpst.Silent
