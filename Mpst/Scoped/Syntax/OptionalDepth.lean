namespace Mpst.Scoped.OptionalDepth

def maxDepth (first rest : Option Nat) : Option Nat := do
  let firstDepth ← first
  let restDepth ← rest
  return max firstDepth restDepth

def DepthLe (left right : Option Nat) : Prop :=
  ∀ bound, right = some bound → ∃ amount, left = some amount ∧ amount ≤ bound

theorem DepthLe.refl (depth : Option Nat) : DepthLe depth depth :=
  fun bound found => ⟨bound, found, Nat.le_refl _⟩

theorem DepthLe.trans {first middle last : Option Nat} (left : DepthLe first middle)
    (right : DepthLe middle last) : DepthLe first last := by
  intro bound found
  obtain ⟨between, defined, upper⟩ := right bound found
  obtain ⟨result, actual, lower⟩ := left between defined
  exact ⟨result, actual, Nat.le_trans lower upper⟩

theorem DepthLe.succ {first rest : Option Nat} (bounded : DepthLe first rest) :
    DepthLe (first.map (· + 1)) (rest.map (· + 1)) := by
  intro bound found
  obtain ⟨previous, defined, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨actual, actualDefined, smaller⟩ := bounded previous defined
  exact ⟨actual + 1, by simp [actualDefined], Nat.succ_le_succ smaller⟩

theorem DepthLe.le_succ (depth : Option Nat) : DepthLe depth (depth.map (· + 1)) := by
  intro bound found
  obtain ⟨previous, defined, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨previous, defined, Nat.le_succ _⟩

theorem DepthLe.zero (depth : Option Nat) : DepthLe (some 0) depth :=
  fun _ _ => ⟨0, rfl, Nat.zero_le _⟩

theorem DepthLe.max_data {first rest : Option Nat} {bound : Nat} (defined : maxDepth first rest = some bound) :
    ∃ left right, first = some left ∧ rest = some right ∧ max left right = bound := by
  cases first with
  | none => cases defined
  | some left =>
    cases rest with
    | none => cases defined
    | some right => exact ⟨left, right, rfl, rfl, Option.some.inj defined⟩

theorem DepthLe.left (first rest : Option Nat) : DepthLe first (maxDepth first rest) := by
  intro bound defined
  obtain ⟨left, right, actual, _, rfl⟩ := DepthLe.max_data defined
  exact ⟨left, actual, Nat.le_max_left _ _⟩

theorem DepthLe.right (first rest : Option Nat) : DepthLe rest (maxDepth first rest) := by
  intro bound defined
  obtain ⟨left, right, _, actual, rfl⟩ := DepthLe.max_data defined
  exact ⟨right, actual, Nat.le_max_right _ _⟩

theorem DepthLe.max {first rest first' rest' : Option Nat}
    (left : DepthLe first' first) (right : DepthLe rest' rest) :
    DepthLe (maxDepth first' rest') (maxDepth first rest) := by
  intro bound defined
  obtain ⟨p, q, firstDefined, restDefined, rfl⟩ := DepthLe.max_data defined
  obtain ⟨p', firstNext, lower⟩ := left p firstDefined
  obtain ⟨q', restNext, upper⟩ := right q restDefined
  exact ⟨Nat.max p' q', by simp [maxDepth, firstNext, restNext], Nat.max_le.mpr
    ⟨Nat.le_trans lower (Nat.le_max_left _ _), Nat.le_trans upper (Nat.le_max_right _ _)⟩⟩

end Mpst.Scoped.OptionalDepth
