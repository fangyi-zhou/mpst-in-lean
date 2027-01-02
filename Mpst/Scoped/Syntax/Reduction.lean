import Mpst.Core.Communication
import Mpst.Scoped.Syntax.Substitution
import Mpst.Core.Trace

namespace Mpst.Scoped.Branches

variable {Guard Label SortName : Type} {depth target : Nat}

/-- The selected alternative has this label, payload signature, and continuation. -/
inductive Selects (label : Label) (sorts : List SortName) (next : Term Guard Label SortName depth) :
    Branches Guard Label SortName depth → Prop where
  | here : Selects label sorts next (.cons label sorts next rest)
  | there : Selects label sorts next rest → Selects label sorts next (.cons other payload continuation rest)

theorem Selects.substitute {label : Label} {sorts : List SortName} {next : Term Guard Label SortName depth}
    {rest : Branches Guard Label SortName depth} (selection : Selects label sorts next rest)
    (sigma : Fin depth → Term Guard Label SortName target) :
    Selects label sorts (next.substitute sigma) (rest.substitute sigma) := by
  induction selection with
  | here => exact .here
  | there _ ih => exact .there ih

theorem Selects.mem_labels {label : Label} {sorts : List SortName} {next : Term Guard Label SortName depth}
    {rest : Branches Guard Label SortName depth} (selection : Selects label sorts next rest) :
    label ∈ rest.labels := by
  induction selection with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

theorem Selects.unique {label : Label} {sorts : List SortName}
    {first second : Term Guard Label SortName depth} {rest : Branches Guard Label SortName depth}
    (left : Selects label sorts first rest) (right : Selects label sorts second rest)
    (distinct : rest.labels.Nodup) : first = second := by
  induction left generalizing second with
  | here =>
    cases right with
    | here => rfl
    | there pos => exact ((List.nodup_cons.mp distinct).1 pos.mem_labels).elim
  | there pos ih =>
    cases right with
    | here => exact ((List.nodup_cons.mp distinct).1 pos.mem_labels).elim
    | there other => exact ih other (List.nodup_cons.mp distinct).2

end Mpst.Scoped.Branches

namespace Mpst.Scoped.Global

variable {Role Label SortName : Type} {depth target : Nat}

local notation "G" => Scoped.Global Role Label SortName
local notation "Alts" => Branches (Channel Role) Label SortName
local notation "Action" => Communication Role Label SortName

def channel (action : Action) : Channel Role :=
  ⟨action.sender, action.receiver, action.distinct⟩

/-- A singleton labelled choice. -/
def message (action : Action) (next : G depth) : G depth :=
  .branch (channel action) action.label action.payloads next .nil

mutual
  /-- Synchronous reduction in a fixed binder context. Unfolding substitutes a
  scoped recursive term directly into its body. -/
  inductive Step (action : Action) : G depth → G depth → Prop where
    | selectHead :
        Step action (.branch (channel action) action.label action.payloads next rest) next
    | selectTail :
        Branches.Selects action.label action.payloads next rest →
        Step action (.branch (channel action) label sorts first rest) next
    | unfold :
        Step action (Term.unfold body) after → Step action (.mu body) after
    | commute {guard : Channel Role} :
        action.Disjoint guard.sender guard.receiver →
        Step action first nextFirst →
        StepAlternatives action rest nextRest →
        Step action (.branch guard label sorts first rest) (.branch guard label sorts nextFirst nextRest)

  inductive StepAlternatives (action : Action) : Alts depth → Alts depth → Prop where
    | nil : StepAlternatives action .nil .nil
    | cons :
        Step action before after →
        StepAlternatives action rest nextRest →
        StepAlternatives action (.cons label sorts before rest) (.cons label sorts after nextRest)
end

/-- Substitution preserves a scoped step, even under a recursive unfolding. -/
theorem Step.substitute {action : Action} {before after : G depth} (step : Step action before after)
    (sigma : Fin depth → G target) : Step action (before.substitute sigma) (after.substitute sigma) := by
  revert sigma
  refine Step.rec
    (motive_1 := fun before after _ => ∀ sigma : Fin depth → G target,
      Step action (before.substitute sigma) (after.substitute sigma))
    (motive_2 := fun before after _ => ∀ sigma : Fin depth → G target,
      StepAlternatives action (before.substitute sigma) (after.substitute sigma))
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _
    exact .selectHead
  · intro _ _ _ _ _ selected sigma
    exact .selectTail (selected.substitute sigma)
  · intro body after _ ih sigma
    simp only [Term.substitute]
    exact .unfold (by rw [← Term.substitute_unfold]; exact ih sigma)
  · intro _ _ _ _ _ _ _ disjoint _ _ first rest sigma
    exact .commute disjoint (first sigma) (rest sigma)
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ _ head tail sigma
    exact .cons (head sigma) (tail sigma)

theorem Step.rename {action : Action} {before after : G depth} (step : Step action before after)
    (rho : Fin depth → Fin target) : Step action (before.rename rho) (after.rename rho) := by
  rw [Term.rename_eq_substitute, Term.rename_eq_substitute]
  exact step.substitute _

theorem run_substitute {actionTrace : List Action} {before after : G depth}
    (path : Run Step actionTrace before after) (sigma : Fin depth → G target) :
    Run Step actionTrace (before.substitute sigma) (after.substitute sigma) := by
  induction path with
  | empty => exact .empty
  | cons head _ ih => exact .cons (head.substitute sigma) ih

theorem Step.guarded_loop (action : Action) (depth : Nat) :
    let loop : G depth := .mu (message action (.var 0))
    Step action loop loop :=
  .unfold .selectHead

end Mpst.Scoped.Global
