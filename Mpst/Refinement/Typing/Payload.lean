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

abbrev World (n : Nat) (X : Type) := GlobalCtx n X (Refinement X)

variable {n : Nat} {X : Type}

def Payload.globalEntry (b : Payload X) (c : Channel (Fin n)) (phase : Phase) :
    Entry X (Refinement X) (Knowledge n) :=
  ⟨b.name, b.ty, ⟨fun r => r == c.sender || r == c.receiver, phase⟩⟩

def Payload.entry (b : Payload X) (m : Mode) : Entry X (Refinement X) Mode :=
  ⟨b.name, b.ty, m⟩

namespace Loop

def active (r : Fin n) (c : Channel (Fin n)) : Bool :=
  r == c.sender || r == c.receiver

def guard (r : Fin n) (c : Channel (Fin n)) : Silent.Guard (Fin n) :=
  if r = c.sender then .act .send c.receiver else
  if r = c.receiver then .act .receive c.sender else .sum

structure Prefix (n : Nat) (L X : Type) where
  action : Silent.Guard (Fin n)
  label : L
  data : Payload X

end Loop

end Mpst.Refinement
