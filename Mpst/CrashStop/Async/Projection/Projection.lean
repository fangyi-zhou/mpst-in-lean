import Mpst.CrashStop.Async.Core.Semantics
import Mpst.Scoped.Projection.Full
import Mpst.Scoped.Projection.Recursive

namespace Mpst.CrashStop.Async.Protocol

variable {n depth : Nat} {Label SortName : Type}

abbrev Global (n : Nat) (Label SortName : Type) := Scoped.Global (Fin n) (Option Label) SortName
abbrev Runtime (n : Nat) (Label SortName : Type) := Scoped.Async.State (Fin n) (Option Label) SortName
abbrev Menu (n : Nat) (Label SortName : Type) := Scoped.Async.Alternatives (Fin n) (Option Label) SortName
abbrev Choices (n : Nat) (Label SortName : Type) :=
  Scoped.Branches (Scoped.Channel (Fin n)) (Option Label) SortName

def channel (c : Scoped.Channel (Fin n)) : Cfsm.Channel n := ⟨c.sender, c.receiver, c.distinct⟩

/- Validate the entire source, even subtrees erased from the sender's view. -/
mutual
  def covered (reliable : Fin n → Bool) : {d : Nat} → Global n Label SortName d → Bool
    | _, .end | _, .var _ => true
    | _, .mu body => covered reliable body
    | _, .branch c l sorts next rest =>
      let labels := l :: rest.labels
      labels.any Option.isSome && (reliable c.sender || labels.any Option.isNone) &&
        (l.isSome || sorts.isEmpty) && covered reliable next && coveredRest reliable rest

  def coveredRest (reliable : Fin n → Bool) : {d : Nat} → Choices n Label SortName d → Bool
    | _, .nil => true
    | _, .cons l sorts next rest =>
      (l.isSome || sorts.isEmpty) && covered reliable next && coveredRest reliable rest
end

def selected : Nat → Choices n Label SortName depth → Option (Global n Label SortName depth)
  | _, .nil => none
  | 0, .cons _ _ g _ => some g
  | i+1, .cons _ _ _ rest => selected i rest

def dataOnly : Choices n Label SortName depth → Choices n Label SortName depth
  | .nil => .nil
  | .cons none _ _ rest => dataOnly rest
  | .cons (some l) sorts g rest => .cons (some l) sorts g (dataOnly rest)

def offer (c : Scoped.Channel (Fin n)) :
    Choices n Label SortName depth → Option (Global n Label SortName depth)
  | .nil => none
  | .cons l sorts g rest => some (.branch c l sorts g rest)

/- A role-specific view lets the existing regular full-merge projector handle
   recursive binders and uninvolved roles. Only the sender loses recovery. -/
mutual
  def view (r : Fin n) : {d : Nat} → Runtime n Label SortName d → Option (Global n Label SortName d)
    | _, .end => some .end
    | _, .var i => some (.var i)
    | _, .mu body => return .mu (← view r body)
    | _, .branch phase l sorts next rest => do
      let choices := Scoped.Branches.cons l sorts (← view r next) (← viewRest r rest)
      match phase with
      | .ready c => offer c (if r = c.sender then dataOnly choices else choices)
      | .pending c j => if r = c.sender then selected j choices else offer c choices

  def viewRest (r : Fin n) : {d : Nat} → Menu n Label SortName d → Option (Choices n Label SortName d)
    | _, .nil => some .nil
    | _, .cons l sorts next rest => return .cons l sorts (← view r next) (← viewRest r rest)
end

variable [DecidableEq Label] [DecidableEq SortName]

def projectAt (r : Fin n) (g : Runtime n Label SortName 0) : Option (Local n Label SortName) :=
  do
    let visible ← view r g
    -- Preserve source binders when plain merge suffices, avoiding vacuous graph binders.
    match Scoped.Global.projectRecursive r visible with
    | some t => if t.distinctLabels then some t else none
    | none => Scoped.Global.projectFull r visible

def project (reliable : Fin n → Bool) (r : Fin n) (g : Global n Label SortName 0) :
    Option (Local n Label SortName) :=
  if g.guarded && g.distinctLabels && covered reliable g then
    projectAt r (Scoped.Async.initial g)
  else none

theorem project_valid {reliable : Fin n → Bool} {r : Fin n} {g : Global n Label SortName 0}
    {t} (ok : project reliable r g = some t) :
    covered reliable g ∧ t.guarded ∧ t.distinctLabels := by
  unfold project at ok
  split at ok
  · rename_i checks
    obtain ⟨_, handlers⟩ := Bool.and_eq_true_iff.mp checks
    obtain ⟨_, _, success⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨handlers, ?_⟩
    split at success
    · rename_i _ plain
      split at success
      · rename_i distinct
        cases success
        exact ⟨Scoped.Global.projectRecursive_guarded plain, distinct⟩
      · cases success
    · exact ⟨Scoped.Global.projectFull_guarded success, Scoped.Global.projectFull_distinctLabels success⟩
  · cases ok

end Mpst.CrashStop.Async.Protocol
