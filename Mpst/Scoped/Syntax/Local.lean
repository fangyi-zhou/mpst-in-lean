import Mpst.Scoped.Syntax.Term
import Mpst.Core.Communication

namespace Mpst.Scoped

abbrev Local (Role Label SortName : Type) := Term (Direction × Role) Label SortName

namespace Local

variable {Role Label SortName : Type}

mutual
  /-- Translate peer identifiers without changing the recursion context. -/
  def mapRole {Target : Type} (map : Role → Option Target) :
      {depth : Nat} → Scoped.Local Role Label SortName depth →
        Option (Scoped.Local Target Label SortName depth)
    | _, .end => some .end
    | _, .var index => some (.var index)
    | _, .mu body => .mu <$> mapRole map body
    | _, .branch (direction, peer) label sorts next rest => do
      return .branch (direction, ← map peer) label sorts (← mapRole map next) (← mapRoleBranches map rest)

  def mapRoleBranches {Target : Type} (map : Role → Option Target) :
      {depth : Nat} → Branches (Direction × Role) Label SortName depth →
        Option (Branches (Direction × Target) Label SortName depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      return .cons label sorts (← mapRole map next) (← mapRoleBranches map rest)
end

end Local

end Mpst.Scoped
