namespace Mpst.Scoped

/-- Inspect the index directly. In a chain of binder environments,
Fin.cases via Fin.induction evaluates discarded lookups at smaller indices. -/
def casesDirect {n : Nat} {motive : Fin (n+1) → Sort u}
    (zero : motive 0) (succ : ∀ i : Fin n, motive i.succ) :
    ∀ i : Fin (n+1), motive i
  | ⟨0, _⟩ => zero
  | ⟨k+1, h⟩ => succ ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Use as a local compiler simplification in modules building deep scopes. -/
theorem casesDirect_eq : @Fin.cases = @casesDirect := by
  funext n motive zero succ i
  cases i using Fin.cases <;> rfl

end Mpst.Scoped
