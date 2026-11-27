import Mpst.Theory.Linear

namespace Mpst

/-- A synchronous communication records the channel, label, and payload sorts. -/
structure Communication (Role Label SortName : Type) where
  sender : Role
  receiver : Role
  distinct : sender ≠ receiver
  label : Label
  payloads : List SortName

namespace Communication

variable {Role Label SortName : Type}

def Disjoint (action : Communication Role Label SortName) (sender receiver : Role) : Prop :=
  action.sender ≠ sender ∧ action.sender ≠ receiver ∧
  action.receiver ≠ sender ∧ action.receiver ≠ receiver

end Communication

namespace Global

variable {Role Label SortName : Type}

abbrev Alternative (Role Label SortName : Type) :=
  Label × List SortName × Global Role Label SortName

mutual
  private def mapVariables (replace : Nat → Nat → Global Role Label SortName) (depth : Nat) :
      Global Role Label SortName → Global Role Label SortName
    | .end => .end
    | .var index => replace depth index
    | .mu body => .mu (mapVariables replace (depth + 1) body)
    | .comm p q distinct first rest =>
      .comm p q distinct (mapVariableAlt replace depth first) (mapVariableAlts replace depth rest)

  private def mapVariableAlt (replace : Nat → Nat → Global Role Label SortName) (depth : Nat) :
      Alternative Role Label SortName → Alternative Role Label SortName
    | (label, sorts, next) => (label, sorts, mapVariables replace depth next)

  private def mapVariableAlts (replace : Nat → Nat → Global Role Label SortName) (depth : Nat) :
      List (Alternative Role Label SortName) → List (Alternative Role Label SortName)
    | [] => []
    | first :: rest => mapVariableAlt replace depth first :: mapVariableAlts replace depth rest
end

/-- Shift indices referring outside a term when placing it beneath new binders. -/
def shiftFree (amount : Nat) (type : Global Role Label SortName) : Global Role Label SortName :=
  mapVariables (fun depth index => .var (if index < depth then index else index + amount)) 0 type

/-- Unfold the outer recursion binder with capture-avoiding substitution. -/
def unfold (body : Global Role Label SortName) : Global Role Label SortName :=
  mapVariables (fun depth index =>
    if index = depth then shiftFree depth (.mu body)
    else .var (if depth < index then index - 1 else index)) 0 body

mutual
  /-- Atomic synchronous reduction. A disjoint action may overtake a choice
  when it is available in every alternative. -/
  inductive Step (action : Communication Role Label SortName) :
      Global Role Label SortName → Global Role Label SortName → Prop where
    | select :
        (action.label, action.payloads, next) ∈ first :: rest →
        Step action (.comm action.sender action.receiver action.distinct first rest) next
    | unfold :
        Step action (Global.unfold body) after →
        Step action (.mu body) after
    | commute :
        action.Disjoint sender receiver →
        Step action first nextFirst →
        StepAlternatives action rest nextRest →
        Step action
          (.comm sender receiver distinct (label, payloads, first) rest)
          (.comm sender receiver distinct (label, payloads, nextFirst) nextRest)

  /-- A common step transforms the continuations while retaining each guard. -/
  inductive StepAlternatives (action : Communication Role Label SortName) :
      List (Alternative Role Label SortName) → List (Alternative Role Label SortName) → Prop where
    | nil : StepAlternatives action [] []
    | cons :
        Step action before after →
        StepAlternatives action rest nextRest →
        StepAlternatives action ((label, sorts, before) :: rest) ((label, sorts, after) :: nextRest)
end

/-- An ordinary message is a singleton choice. -/
def message (action : Communication Role Label SortName) (next : Global Role Label SortName) :
    Global Role Label SortName :=
  .comm action.sender action.receiver action.distinct (action.label, action.payloads, next) []

theorem Step.prefix_step (action : Communication Role Label SortName) (g : Global Role Label SortName) :
    Step action (message action g) g :=
  .select (List.mem_cons_self)

theorem Step.commute_prefix {action guard : Communication Role Label SortName}
    {before after : Global Role Label SortName}
    (independent : action.Disjoint guard.sender guard.receiver) (reduces : Step action before after) :
    Step action (message guard before) (message guard after) :=
  .commute independent reduces .nil

theorem Step.guarded_loop (action : Communication Role Label SortName) :
    let g := .mu (message action (.var 0))
    Step action g g := by
  apply Step.unfold
  exact Step.prefix_step action _

end Global

namespace Linear

def Action.toCommunication {n l : Nat} (act : Action n l) : Communication (Fin n) (Fin l) Unit :=
  ⟨act.sender, act.receiver, act.distinct, act.label, []⟩

/-- The branching reduction contains the synchronous steps ported from Agda. -/
theorem Global.step_toCore {n l : Nat} {act : Action n l} {g g' : Global n l}
    (step : Linear.Global.Step act g g') :
    Mpst.Global.Step act.toCommunication g.toCore g'.toCore := by
  induction step with
  | @consume g => exact Mpst.Global.Step.prefix_step act.toCommunication g.toCore
  | @commute guard _ _ independent _ ih =>
    exact Mpst.Global.Step.commute_prefix (guard := guard.toCommunication) independent ih

end Linear

end Mpst
