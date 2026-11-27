namespace Mpst

/-- `p → q : { ℓᵢ(Sᵢ).Gᵢ }`, `μ.G`, de Bruijn variables, and termination.
A single message is a branching interaction with one alternative. -/
inductive Global (Role Label PayloadSort : Type) where
  | end
  | comm (sender receiver : Role) (distinct : sender ≠ receiver)
      (first : Label × List PayloadSort × Global Role Label PayloadSort)
      (rest : List (Label × List PayloadSort × Global Role Label PayloadSort))
  | mu (body : Global Role Label PayloadSort)
  | var (index : Nat)
  deriving Repr

end Mpst
