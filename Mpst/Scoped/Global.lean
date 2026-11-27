import Mpst.Scoped
import Mpst.Theory.Synchronous

namespace Mpst.Scoped.Global

variable {Role Label SortName : Type}

mutual
  /-- Forget the scope indices for use with the existing reduction model. -/
  def erase : {depth : Nat} → Scoped.Global Role Label SortName depth →
      Mpst.Global Role Label SortName
    | _, .end => .end
    | _, .branch channel label sorts next rest =>
      .comm channel.sender channel.receiver channel.distinct
        (label, sorts, erase next) (eraseBranches rest)
    | _, .mu body => .mu (erase body)
    | _, .var index => .var index.val

  def eraseBranches : {depth : Nat} → Branches (Channel Role) Label SortName depth →
      List (Mpst.Global.Alternative Role Label SortName)
    | _, .nil => []
    | _, .cons label sorts next rest => (label, sorts, erase next) :: eraseBranches rest
end

instance [Repr Role] [Repr Label] [Repr SortName] {depth : Nat} :
    Repr (Scoped.Global Role Label SortName depth) where
  reprPrec g prec := reprPrec (erase g) prec

end Mpst.Scoped.Global
