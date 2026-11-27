import Mpst.Scoped
import Mpst.Theory.Projection

namespace Mpst.Scoped

abbrev Local (Role Label SortName : Type) := Term (Direction × Role) Label SortName

namespace Local

variable {Role Label SortName : Type}

mutual
  /-- Forget the binder indices at the boundary of the existing local-type model. -/
  def erase : {depth : Nat} → Scoped.Local Role Label SortName depth →
      Mpst.Local Role Label SortName
    | _, .end => .end
    | _, .branch (direction, peer) label sorts next rest =>
      .branch direction peer (label, sorts, erase next) (eraseBranches rest)
    | _, .mu body => .mu (erase body)
    | _, .var index => .var index.val

  def eraseBranches : {depth : Nat} → Branches (Direction × Role) Label SortName depth →
      List (Mpst.Local.Alternative Role Label SortName)
    | _, .nil => []
    | _, .cons label sorts next rest => (label, sorts, erase next) :: eraseBranches rest
end

instance [Repr Role] [Repr Label] [Repr SortName] {depth : Nat} :
    Repr (Scoped.Local Role Label SortName depth) where
  reprPrec type prec := reprPrec (erase type) prec

mutual
  /-- Reify an erased local type, checking a bound for every variable. -/
  def reify : (depth : Nat) → (type : Mpst.Local Role Label SortName) →
      Option { withScope : Scoped.Local Role Label SortName depth // erase withScope = type }
    | _, .end => some ⟨.end, rfl⟩
    | depth, .branch direction peer (label, sorts, next) rest => do
      let head ← reify depth next
      let tail ← reifyBranches depth rest
      return ⟨.branch (direction, peer) label sorts head.val tail.val,
        by simp only [erase, head.property, tail.property]⟩
    | depth, .mu body => do
      let withScope ← reify (depth + 1) body
      return ⟨.mu withScope.val, by simp only [erase, withScope.property]⟩
    | depth, .var index =>
      if bound : index < depth then some ⟨.var ⟨index, bound⟩, rfl⟩ else none

  def reifyBranches : (depth : Nat) → (alts : List (Mpst.Local.Alternative Role Label SortName)) →
      Option { withScope : Branches (Direction × Role) Label SortName depth //
        eraseBranches withScope = alts }
    | _, [] => some ⟨.nil, rfl⟩
    | depth, (label, sorts, next) :: rest => do
      let head ← reify depth next
      let tail ← reifyBranches depth rest
      return ⟨.cons label sorts head.val tail.val,
        by simp only [eraseBranches, head.property, tail.property]⟩
end

end Local

end Mpst.Scoped
