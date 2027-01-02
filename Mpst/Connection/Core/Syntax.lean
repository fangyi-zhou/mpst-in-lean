import Mpst.Theory.Cfsm.Async

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type}

def reverse (c : Channel n) : Channel n := ⟨c.receiver, c.sender, c.distinct.symm⟩

@[simp] theorem reverse_reverse (c : Channel n) : reverse (reverse c) = c := rfl

@[simp] theorem reverse_ne (c : Channel n) : reverse c ≠ c :=
  fun eq => c.distinct (congrArg Cfsm.Channel.receiver eq)

/-- Local prefixes. A connection label is synchronised, never enqueued. -/
inductive Port (n : Nat) (Label : Type) where
  | request (peer : Fin n) (label : Label)
  | accept (peer : Fin n) (label : Label)
  | send (peer : Fin n) (label : Label)
  | recv (peer : Fin n) (label : Label)
  | disconnect (peer : Fin n)
  deriving DecidableEq

/-- A disconnect is named by the incoming channel its receiver closes. -/
inductive Event (n : Nat) (Label : Type) where
  | connect (c : Channel n) (label : Label)
  | data (event : Cfsm.Event n Label)
  | disconnect (c : Channel n)
  deriving DecidableEq

def Event.port (e : Event n Label) (r : Fin n) : Option (Port n Label) :=
  match e with
  | .connect c l =>
    if r = c.sender then some (.request c.receiver l)
    else if r = c.receiver then some (.accept c.sender l) else none
  | .data a =>
    if r = a.subject then some (match a.direction with
      | .send => .send a.channel.receiver a.message
      | .receive => .recv a.channel.sender a.message) else none
  | .disconnect c => if r = c.receiver then some (.disconnect c.sender) else none

def Event.Subject (e : Event n Label) (r : Fin n) := e.port r ≠ none

@[simp] theorem handshake_subject {c : Channel n} {l : Label} {r : Fin n} :
    (Event.connect c l).Subject r ↔ r = c.sender ∨ r = c.receiver := by
  simp [Event.Subject, Event.port]; split <;> simp_all

end Mpst.Connection
