namespace Mpst

/-- Global syntax of the erased reduction model. The executable frontend
produces `Mpst.Scoped.Global` and erases indices to use this model. -/
inductive Global (Role Label PayloadSort : Type) where
  | end
  | comm (sender receiver : Role) (distinct : sender ≠ receiver)
      (first : Label × List PayloadSort × Global Role Label PayloadSort)
      (rest : List (Label × List PayloadSort × Global Role Label PayloadSort))
  | mu (body : Global Role Label PayloadSort)
  | var (index : Nat)
  deriving Repr

end Mpst
