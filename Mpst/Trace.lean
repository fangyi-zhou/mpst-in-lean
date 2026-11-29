namespace Mpst

/-- A finite path labelled by the actions of a transition system. -/
inductive Run {Action State : Type} (step : Action → State → State → Prop) :
    List Action → State → State → Prop where
  | empty : Run step [] start start
  | cons : step event start middle → Run step remaining middle finish →
      Run step (event :: remaining) start finish

theorem Run.append {Action State : Type} {step : Action → State → State → Prop}
    {before middle after : State} {prefixTrace suffixTrace : List Action}
    (first : Run step prefixTrace before middle) (rest : Run step suffixTrace middle after) :
    Run step (prefixTrace ++ suffixTrace) before after := by
  induction first with
  | empty => exact rest
  | cons head _ ih => exact .cons head (ih rest)

theorem Run.split_append {Action State : Type} {step : Action → State → State → Prop}
    {before after : State} (first : List Action) {rest : List Action}
    (run : Run step (first ++ rest) before after) :
    ∃ middle, Run step first before middle ∧ Run step rest middle after := by
  induction first generalizing before with
  | nil => exact ⟨before, .empty, run⟩
  | cons event front ih =>
    cases run with
    | cons moved tail =>
      obtain ⟨middle, firstRun, restRun⟩ := ih tail
      exact ⟨middle, .cons moved firstRun, restRun⟩

end Mpst
