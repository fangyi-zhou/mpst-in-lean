import Mpst.Scribble.Control

namespace Mpst.Scribble.Control

mutual
  private def mapVariables (replace : Nat → Nat → Control) (depth : Nat) : Control → Control
    | .stop => .stop
    | .transfer action next => .transfer action (mapVariables replace depth next)
    | .choice sender receiver distinct first rest =>
      .choice sender receiver distinct (mapVariableAlt replace depth first)
        (mapVariableAlts replace depth rest)
    | .recursion body => .recursion (mapVariables replace (depth + 1) body)
    | .jump index => replace depth index

  private def mapVariableAlt (replace : Nat → Nat → Control) (depth : Nat) :
      Alternative → Alternative
    | (label, sorts, next) => (label, sorts, mapVariables replace depth next)

  private def mapVariableAlts (replace : Nat → Nat → Control) (depth : Nat) :
      List Alternative → List Alternative
    | [] => []
    | first :: rest => mapVariableAlt replace depth first :: mapVariableAlts replace depth rest
end

private def shiftFree (amount : Nat) (body : Control) : Control :=
  mapVariables (fun depth index => .jump (if index < depth then index else index + amount)) 0 body

/-- Substitute the enclosing recursion for jumps to its binder. -/
def unfold (body : Control) : Control :=
  mapVariables (fun depth index =>
    if index = depth then shiftFree depth (.recursion body)
    else .jump (if depth < index then index - 1 else index)) 0 body

mutual
  private theorem encode_mapVariables (replace : Nat → Nat → Control) :
      ∀ (term : Control) (depth : Nat), (mapVariables replace depth term).encode =
        Global.mapVariables (fun d i => (replace d i).encode) depth term.encode
    | .stop, _ => rfl
    | .transfer action next, depth => by
      simp only [mapVariables, encode, Global.message, Global.mapVariables, Global.mapVariableAlt,
        Global.mapVariableAlts, encode_mapVariables replace next depth]
    | .choice sender receiver distinct first rest, depth => by
      simp only [mapVariables, encode, Global.mapVariables,
        encode_mapVariableAlt replace first depth, encode_mapVariableAlts replace rest depth]
    | .recursion body, depth => by
      simp only [mapVariables, encode, Global.mapVariables, encode_mapVariables replace body (depth + 1)]
    | .jump index, _ => rfl

  private theorem encode_mapVariableAlt (replace : Nat → Nat → Control) :
      ∀ (alt : Alternative) (depth : Nat), encodeAlternative (mapVariableAlt replace depth alt) =
        Global.mapVariableAlt (fun d i => (replace d i).encode) depth (encodeAlternative alt)
    | (label, sorts, next), depth => by
      simp only [mapVariableAlt, encodeAlternative, Global.mapVariableAlt,
        encode_mapVariables replace next depth]

  private theorem encode_mapVariableAlts (replace : Nat → Nat → Control) :
      ∀ (alts : List Alternative) (depth : Nat), encodeAlternatives (mapVariableAlts replace depth alts) =
        Global.mapVariableAlts (fun d i => (replace d i).encode) depth (encodeAlternatives alts)
    | [], _ => rfl
    | first :: rest, depth => by
      simp only [mapVariableAlts, encodeAlternatives, Global.mapVariableAlts,
        encode_mapVariableAlt replace first depth, encode_mapVariableAlts replace rest depth]
end

private theorem encode_shiftFree (amount : Nat) (term : Control) :
    (shiftFree amount term).encode = Global.shiftFree amount term.encode := by
  unfold shiftFree Global.shiftFree
  rw [encode_mapVariables]
  rfl

theorem encode_unfold (body : Control) : body.unfold.encode = Global.unfold body.encode := by
  unfold unfold Global.unfold
  rw [encode_mapVariables]
  congr 1
  funext depth index
  by_cases eq : index = depth
  · simp [eq, encode_shiftFree, encode]
  · simp [eq, encode]

mutual
  /-- Atomic synchronous reduction of the supported Scribble control form.
  A choice is selected by its initial transfer. An independent transfer can
  pass a choice only if it can occur in every branch. -/
  inductive Step (action : Action) : Control → Control → Prop where
    | transfer : Step action (.transfer action next) next
    | passTransfer {guard : Action} : action.Disjoint guard.sender guard.receiver → Step action before after →
        Step action (.transfer guard before) (.transfer guard after)
    | choose :
        (action.label, action.payloads, next) ∈ first :: rest →
        Step action (.choice action.sender action.receiver action.distinct first rest) next
    | passChoice :
        action.Disjoint sender receiver → Step action first nextFirst →
        BranchSteps action rest nextRest →
        Step action
          (.choice sender receiver distinct (label, sorts, first) rest)
          (.choice sender receiver distinct (label, sorts, nextFirst) nextRest)
    | unfold :
        Step action body.unfold after → Step action (.recursion body) after

  inductive BranchSteps (action : Action) : List Alternative → List Alternative → Prop where
    | nil : BranchSteps action [] []
    | cons :
        Step action before after → BranchSteps action rest nextRest →
        BranchSteps action ((label, sorts, before) :: rest) ((label, sorts, after) :: nextRest)
end

end Mpst.Scribble.Control
