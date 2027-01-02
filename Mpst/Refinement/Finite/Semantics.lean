import Mpst.Refinement.Typing.Expression
import Mpst.Silent

namespace Mpst.Refinement
open Scoped

/-- A symbolic payload records the identity and predicate, even on a silent branch.
    The original message label remains separate for disjointness checks. -/
structure Payload (X : Type) where
  name : X
  ty : Refinement X
  deriving DecidableEq

abbrev GType (n : Nat) (L X : Type) := Silent.Protocol (Fin n) L (Payload X)
abbrev LType (n : Nat) (L X : Type) := Silent.Endpoint (Fin n) L (Payload X)
abbrev Action (n : Nat) (L X : Type) := Communication (Fin n) L (Payload X)
abbrev World (n : Nat) (X : Type) := GlobalCtx n X (Refinement X)
abbrev GlobalState (n : Nat) (L X : Type) := World n X × GType n L X
abbrev LocalState (n : Nat) (L X : Type) := Ctx X × LType n L X
abbrev Config (n : Nat) (L X : Type) := Fin n → LocalState n L X

variable {n : Nat} {L X : Type}

def Payload.globalEntry (b : Payload X) (c : Channel (Fin n)) (phase : Phase) :
    Entry X (Refinement X) (Knowledge n) :=
  ⟨b.name, b.ty, ⟨fun r => r == c.sender || r == c.receiver, phase⟩⟩

def Payload.entry (b : Payload X) (m : Mode) : Entry X (Refinement X) Mode :=
  ⟨b.name, b.ty, m⟩

def Config.control (s : Config n L X) := fun r => (s r).2

variable [DecidableEq X]

/-- Figures 3.5 and 3.6 for finite protocols with named payload bindings.
    G-Cnt leaves the skipped prefix in place and records pending knowledge. -/
inductive GlobalStep (a : Action n L X) : GlobalState n L X → GlobalState n L X → Prop where
  | select : Silent.Head g c bs → a.sender = c.sender → a.receiver = c.receiver →
      a.payloads = [b] → Branches.Selects a.label [b] h bs →
      expand (Payload.globalEntry b c .actual) Γ = some Δ → GlobalStep a (Γ, g) (Δ, h)
  | commute : Silent.Head g c (.cons l [b] f .nil) →
      Silent.Outside a.sender c → Silent.Outside a.receiver c →
      expand (Payload.globalEntry b c .pending) Γ = some Θ →
      GlobalStep a (Θ, f) (Δ, h) → GlobalStep a (Γ, g) (Δ, Silent.wrap c l [b] h)

inductive LocalStep (d : Direction) (p : Fin n) (k : L) (s : List (Payload X)) :
    LocalState n L X → LocalState n L X → Prop where
  | act : Silent.Exposed x (.act d p) ts →
      s = [b] → Branches.Selects k [b] y ts →
      expand (Payload.entry b .omega) Γ = some Δ → LocalStep d p k s (Γ, x) (Δ, y)
  | pre : Silent.Exposed x .sum ts → Branches.Selects l [b] z ts →
      expand (Payload.entry b .zero) Γ = some Θ →
      LocalStep d p k s (Θ, z) (Δ, y) → LocalStep d p k s (Γ, x) (Δ, y)

structure ConfigStep (a : Action n L X) (s t : Config n L X) : Prop where
  send : LocalStep .send a.receiver a.label a.payloads (s a.sender) (t a.sender)
  recv : LocalStep .receive a.sender a.label a.payloads (s a.receiver) (t a.receiver)
  idle : ∀ r, r ≠ a.sender → r ≠ a.receiver → t r = s r

theorem GlobalStep.control {a : Action n L X} {g h} (step : GlobalStep a g h) :
    Silent.Step a g.2 h.2 := by
  induction step with
  | select hd p q eq sel _ => exact .select hd p q (eq.symm ▸ sel)
  | commute hd p q _ _ ih => exact .commute hd p q ih

theorem LocalStep.control {p d s k} {x y : LocalState n L X} (step : LocalStep d p k s x y) :
    Silent.Visible d p k s x.2 y.2 := by
  induction step with
  | act e eq sel _ =>
    cases e with | head h => exact .act h (eq.symm ▸ sel)
  | pre e sel _ _ ih =>
    cases e with | head h => exact .pre (.skip h sel) ih

theorem ConfigStep.silent {a : Action n L X} {x y} (step : ConfigStep a x y) :
    Silent.Sync a (Config.control x) (Config.control y) :=
  ⟨step.send.control, step.recv.control, fun r p q => congrArg Prod.snd (step.idle r p q)⟩

end Mpst.Refinement
