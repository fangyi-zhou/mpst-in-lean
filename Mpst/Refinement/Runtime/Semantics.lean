import Mpst.Refinement.Recursive.Substitution
import Mpst.Refinement.Recursive.Bridge

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k m : Nat} {L : Type}

/-- Free data indices count backwards, runtime identities count upwards.
    Each unfolded parameter and each payload consumes one level. -/
def level (i : Fin k) : Nat := k - (i.val + 1)

@[simp] theorem level_succ (i : Fin k) : level i.succ = level i := by
  simp only [level, Fin.val_succ]; omega

@[simp] theorem level_zero : level (0 : Fin (k+1)) = k := by simp [level]

theorem level_lt (i : Fin k) : level i < k := by unfold level; omega

def stamp (ty : Refinement (Fin k)) : Payload Nat :=
  ⟨k, ⟨ty.base, ty.pred.rename (Option.map level)⟩⟩

structure Event (n : Nat) (L : Type) where
  channel : Channel (Fin n)
  label : L
  data : Payload Nat

def Event.control (e : Event n L) : Communication (Fin n) L Base :=
  ⟨e.channel.sender, e.channel.receiver, e.channel.distinct, e.label, [e.data.ty.base]⟩

/-- Pending singleton prefixes surround a cursor in the promoted world.
    Their levels identify precisely which entries are still pending. -/
inductive State (n : Nat) (L : Type) where
  | cursor {k : Nat} (Γ : World n (Fin k)) (g : Global n L k 0)
  | hold (e : Event n L) (rest : State n L)

def State.control : State n L → Silent.Protocol (Fin n) L Base
  | .cursor _ g => erase g
  | .hold e s => Silent.wrap e.channel e.label [e.data.ty.base] s.control

def State.world : State n L → World n Nat
  | .cursor Γ _ => Γ.map fun a =>
      ⟨level a.name, ⟨a.ty.base, a.ty.pred.rename (Option.map level)⟩, a.mode⟩
  | .hold e s => s.world.map fun a =>
      if a.name = e.data.name then { a with mode.phase := .pending } else a

def start (g : Source n L) : State n L := .cursor [] g.tree

def after (Γ : World n (Fin k)) (c : Channel (Fin n)) (ty : Refinement (Fin k))
    (next : Global n L (k+1) 0) : State n L :=
  .cursor (bindData Γ (fun r => Loop.active r c) ty) next

def Independent (e : Event n L) (c : Channel (Fin n)) :=
  Silent.Outside e.channel.sender c ∧ Silent.Outside e.channel.receiver c

/-- G-Cnt reserves only singleton prefixes. A later overtaking step
    crosses the existing reservation without allocating another name. -/
inductive Step : Event n L → State n L → State n L → Prop where
  | select {k m : Nat} {Γ : World n (Fin k)} {c ls ty}
      {next : Fin (m+1) → Global n L (k+1) 0} (i : Fin (m+1)) :
      Step ⟨c, ls i, stamp (ty i)⟩ (.cursor Γ (.choice c ls ty next))
        (after Γ c (ty i) (next i))
  | pass {k : Nat} {Γ : World n (Fin k)} {c ls ty} {next : Fin 1 → Global n L (k+1) 0}
      {e s} : Independent e c → Step e (after Γ c (ty 0) (next 0)) s →
      Step e (.cursor Γ (.choice c ls ty next)) (.hold ⟨c, ls 0, stamp (ty 0)⟩ s)
  | resume {e s} : Step e (.hold e s) s
  | cross {e f s t} : Independent e f.channel → Step e s t → Step e (.hold f s) (.hold f t)
  | loop {k : Nat} {Γ : World n (Fin k)} {p ty a} {body : Global n L (k+1) 1}
      {e s} : Step e (.cursor (bindData Γ p ty) (unfold p ty body)) s →
      Step e (.cursor Γ (.loop p ty a body)) s

inductive Endpoint (n : Nat) (L : Type) where
  | atType {k : Nat} (ctx : Ctx Nat) (x : Local n L k 0)

def Endpoint.control : Endpoint n L → Silent.Endpoint (Fin n) L Base
  | .atType _ x => erase x

def Endpoint.context : Endpoint n L → Ctx Nat
  | .atType ctx _ => ctx

def advance (ctx : Ctx Nat) (mode : Mode) (ty : Refinement (Fin k))
    (x : Local n L (k+1) 0) : Endpoint n L :=
  .atType (ctx ++ [(stamp ty).entry mode]) x

/-- The silent prefix must lead to the same visible move. An irrelevant
    parameter enters the context at mode zero even without an argument. -/
inductive Move : Direction → Fin n → L → Payload Nat → Endpoint n L → Endpoint n L → Prop where
  | act {k m : Nat} {ctx d p ls ty} {next : Fin (m+1) → Local n L (k+1) 0} (i : Fin (m+1)) :
      Move d p (ls i) (stamp (ty i)) (.atType ctx (.choice (.act d p) ls ty next))
        (advance ctx .omega (ty i) (next i))
  | skip {k m : Nat} {ctx d p l b y ls ty} {next : Fin (m+1) → Local n L (k+1) 0}
      (i : Fin (m+1)) : Move d p l b (advance ctx .zero (ty i) (next i)) y →
      Move d p l b (.atType ctx (.choice .sum ls ty next)) y
  | loop {k : Nat} {ctx d p l b y u ty a} {body : Local n L (k+1) 1} :
      Move d p l b (advance ctx (if u then .omega else .zero) ty (unfold u ty body)) y →
      Move d p l b (.atType ctx (.loop u ty a body)) y

abbrev Network (n : Nat) (L : Type) := Fin n → Endpoint n L

structure Sync (e : Event n L) (x y : Network n L) : Prop where
  send : Move .send e.channel.receiver e.label e.data (x e.channel.sender) (y e.channel.sender)
  recv : Move .receive e.channel.sender e.label e.data (x e.channel.receiver) (y e.channel.receiver)
  idle : ∀ r, Silent.Outside r e.channel → y r = x r

end Mpst.Refinement.Recursive
