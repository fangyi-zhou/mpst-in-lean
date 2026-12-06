namespace Mpst

inductive Direction where
  | send
  | receive
  deriving DecidableEq, Repr

/-- A synchronous communication records the channel, label, and payload sorts. -/
structure Communication (Role Label SortName : Type) where
  sender : Role
  receiver : Role
  distinct : sender ≠ receiver
  label : Label
  payloads : List SortName

namespace Communication

variable {Role Label SortName : Type}

def Disjoint (action : Communication Role Label SortName) (sender receiver : Role) : Prop :=
  action.sender ≠ sender ∧ action.sender ≠ receiver ∧
  action.receiver ≠ sender ∧ action.receiver ≠ receiver

end Communication

end Mpst
