import Mpst.Scoped.Syntax.Term
import Mpst.Core.Communication

namespace Mpst.Process

variable {Role Label SortName : Type}

/-- Runtime values for the payload signature of one message. -/
def Payload (Value : SortName → Type) : List SortName → Type
  | [] => Unit
  | sort :: sorts => Value sort × Payload Value sorts

structure Message (Label : Type) {SortName : Type} (Value : SortName → Type) where
  label : Label
  sorts : List SortName
  payload : Payload Value sorts

mutual
  /-- Endpoint programs with scoped recursion and host-language value binders. -/
  inductive Proc (Role Label : Type) {SortName : Type} (Value : SortName → Type) : Nat → Type where
    | stop {depth : Nat} : Proc Role Label Value depth
    | send {depth : Nat} (peer : Role) (message : Message Label Value)
        (next : Proc Role Label Value depth) : Proc Role Label Value depth
    | recv {depth : Nat} (peer : Role) (inputs : Inputs Role Label Value depth) :
        Proc Role Label Value depth
    | cond {depth : Nat} (test : Bool) (whenTrue whenFalse : Proc Role Label Value depth) :
        Proc Role Label Value depth
    | mu {depth : Nat} (body : Proc Role Label Value (depth + 1)) : Proc Role Label Value depth
    /-- Implement a recursive type using code for one unfolding of that type. -/
    | roll {depth : Nat} (program : Proc Role Label Value depth) : Proc Role Label Value depth
    | var {depth : Nat} (index : Fin depth) : Proc Role Label Value depth

  /-- Each external-choice continuation is bound over its own payload signature. -/
  inductive Inputs (Role Label : Type) {SortName : Type} (Value : SortName → Type) : Nat → Type where
    | nil {depth : Nat} : Inputs Role Label Value depth
    | cons {depth : Nat} (label : Label) (sorts : List SortName)
        (next : Payload Value sorts → Proc Role Label Value depth)
        (rest : Inputs Role Label Value depth) : Inputs Role Label Value depth
end

variable {Value : SortName → Type} {source target depth : Nat}

local notation "P" => Proc Role Label Value
local notation "I" => Inputs Role Label Value

mutual
  def Proc.rename : {source target : Nat} → (Fin source → Fin target) → P source → P target
    | _, _, _, .stop => .stop
    | _, _, f, .send peer message next => .send peer message (next.rename f)
    | _, _, f, .recv peer inputs => .recv peer (inputs.rename f)
    | _, _, f, .cond test yes no => .cond test (yes.rename f) (no.rename f)
    | _, _, f, .roll program => .roll (program.rename f)
    | _, _, f, .mu body => .mu (body.rename (Scoped.liftRenaming f))
    | _, _, f, .var index => .var (f index)

  def Inputs.rename : {source target : Nat} → (Fin source → Fin target) → I source → I target
    | _, _, _, .nil => .nil
    | _, _, f, .cons label sorts next rest =>
        .cons label sorts (fun payload => (next payload).rename f) (rest.rename f)
end

def Proc.liftSubstitution (sigma : Fin source → P target) : Fin (source + 1) → P (target + 1) :=
  Fin.cases (.var 0) (fun index => (sigma index).rename Fin.succ)

mutual
  def Proc.substitute : {source target : Nat} → (Fin source → P target) → P source → P target
    | _, _, _, .stop => .stop
    | _, _, sigma, .send peer message next => .send peer message (next.substitute sigma)
    | _, _, sigma, .recv peer inputs => .recv peer (inputs.substitute sigma)
    | _, _, sigma, .cond test yes no => .cond test (yes.substitute sigma) (no.substitute sigma)
    | _, _, sigma, .roll program => .roll (program.substitute sigma)
    | _, _, sigma, .mu body => .mu (body.substitute (Proc.liftSubstitution sigma))
    | _, _, sigma, .var index => sigma index

  def Inputs.substitute : {source target : Nat} → (Fin source → P target) → I source → I target
    | _, _, _, .nil => .nil
    | _, _, sigma, .cons label sorts next rest =>
        .cons label sorts (fun payload => (next payload).substitute sigma) (rest.substitute sigma)
end

def Proc.unfold (body : P (depth + 1)) : P depth :=
  body.substitute (Fin.cases (.mu body) .var)

inductive Inputs.Selects : Message Label Value → P depth → I depth → Prop where
  | here : Selects ⟨label, sorts, payload⟩ (continuation payload)
      (.cons label sorts continuation rest)
  | there : Selects message next rest → Selects message next (.cons label sorts continuation rest)

/-- Conditionals and recursion are transparent in the communication LTS. -/
inductive Step (peer : Role) (message : Message Label Value) :
    Direction → P depth → P depth → Prop where
  | send : Step peer message .send (.send peer message next) next
  | recv : Inputs.Selects message next inputs → Step peer message .receive (.recv peer inputs) next
  | condTrue : Step peer message direction yes next →
      Step peer message direction (.cond true yes no) next
  | condFalse : Step peer message direction no next →
      Step peer message direction (.cond false yes no) next
  | roll : Step peer message direction program next → Step peer message direction (.roll program) next
  | unfold : Step peer message direction body.unfold next →
      Step peer message direction (.mu body) next

end Mpst.Process
