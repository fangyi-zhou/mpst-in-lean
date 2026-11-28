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

mutual
  theorem reify_erase : ∀ {depth : Nat} (type : Scoped.Local Role Label SortName depth),
      (reify depth (erase type)).map Subtype.val = some type
    | _, .end => rfl
    | _, .var index => by simp [erase, reify, index.isLt]
    | depth, .mu body => by
      have recovered := reify_erase body
      cases run : reify (depth + 1) (erase body) with
      | none => simp [run] at recovered
      | some body' =>
        have same : body'.val = body := by simpa [run] using recovered
        simp [erase, reify, run, same]
    | depth, .branch (direction, peer) label sorts next rest => by
      have head := reify_erase next
      have tail := reifyBranches_erase rest
      cases headRun : reify depth (erase next) with
      | none => simp [headRun] at head
      | some first =>
        cases tailRun : reifyBranches depth (eraseBranches rest) with
        | none => simp [tailRun] at tail
        | some remaining =>
          have headEq : first.val = next := by simpa [headRun] using head
          have tailEq : remaining.val = rest := by simpa [tailRun] using tail
          simp [erase, reify, headRun, tailRun, headEq, tailEq]

  theorem reifyBranches_erase : ∀ {depth : Nat} (rest : Branches (Direction × Role) Label SortName depth),
      (reifyBranches depth (eraseBranches rest)).map Subtype.val = some rest
    | _, .nil => rfl
    | depth, .cons label sorts next rest => by
      have head := reify_erase next
      have tail := reifyBranches_erase rest
      cases headRun : reify depth (erase next) with
      | none => simp [headRun] at head
      | some first =>
        cases tailRun : reifyBranches depth (eraseBranches rest) with
        | none => simp [tailRun] at tail
        | some remaining =>
          have headEq : first.val = next := by simpa [headRun] using head
          have tailEq : remaining.val = rest := by simpa [tailRun] using tail
          simp [eraseBranches, reifyBranches, headRun, tailRun, headEq, tailEq]
end

theorem erase_injective {depth : Nat} {first second : Scoped.Local Role Label SortName depth}
    (same : erase first = erase second) : first = second := by
  apply Option.some.inj
  rw [← reify_erase first, ← reify_erase second, same]

end Local

end Mpst.Scoped
