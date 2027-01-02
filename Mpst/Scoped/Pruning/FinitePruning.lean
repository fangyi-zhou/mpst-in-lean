namespace Mpst.Scoped.FinitePruning

variable {State : Type} [DecidableEq State]

def member (states : List State) (state : State) : Bool := decide (state ∈ states)

@[simp] theorem member_eq_true {states : List State} {state : State} :
    member states state = true ↔ state ∈ states := by simp [member]

def prune (test : (State → Bool) → State → Bool) (states : List State) : List State :=
  states.filter (test (member states))

private theorem prune_sublist (test : (State → Bool) → State → Bool) (states : List State) :
    (prune test states).Sublist states := List.filter_sublist

/-- Repeatedly remove states whose requirements fail. Each recursive call
strictly decreases the surviving list, so this terminates on cyclic graphs. -/
def stabilize (test : (State → Bool) → State → Bool) (states : List State) : List State :=
  let next := prune test states
  if next.length < states.length then stabilize test next else states
termination_by states.length

theorem stabilize_fixed (test : (State → Bool) → State → Bool) (states : List State) :
    prune test (stabilize test states) = stabilize test states := by
  rw [stabilize]
  by_cases fewer : (prune test states).length < states.length
  · rw [ite_eq_left fewer]
    exact stabilize_fixed test (prune test states)
  · rw [ite_eq_right fewer]
    exact (prune_sublist test states).eq_of_length_le (Nat.le_of_not_lt fewer)
termination_by states.length

theorem stabilize_passes (test : (State → Bool) → State → Bool) {states : List State} {state : State}
    (survives : state ∈ stabilize test states) : test (member (stabilize test states)) state = true := by
  have checks : state ∈ prune test (stabilize test states) := by
    rw [stabilize_fixed]
    exact survives
  exact (List.mem_filter.mp checks).2

/-- Any set of states that supports its own requirements survives. The
predicate need only be used in the proof, so it need not be decidable. -/
theorem stabilize_preserves (test : (State → Bool) → State → Bool) (kept : State → Prop)
    (supports : ∀ states, (∀ s, kept s → s ∈ states) →
      ∀ s, kept s → test (member states) s = true)
    (states : List State) (included : ∀ s, kept s → s ∈ states) :
    ∀ s, kept s → s ∈ stabilize test states := by
  rw [stabilize]
  by_cases fewer : (prune test states).length < states.length
  · rw [ite_eq_left fewer]
    apply stabilize_preserves test kept supports (prune test states)
    intro s member
    exact List.mem_filter.mpr ⟨included s member, supports states included s member⟩
  · rw [ite_eq_right fewer]
    exact included
termination_by states.length

end Mpst.Scoped.FinitePruning
