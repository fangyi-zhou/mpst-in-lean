import Mpst.Core.Communication
import Mpst.Scoped.Syntax.Term

namespace Mpst.Scribble

open Mpst.Scoped (Channel)

abbrev ActionOf (ρ : Type) := Mpst.Communication ρ String String
abbrev Action := ActionOf String

abbrev GlobalOf (ρ : Type) := Mpst.Scoped.Global ρ String String
abbrev ScopedGlobalType := GlobalOf String

variable {ρ : Type}

mutual
  /-- Resolved Scribble control with a variable only for an enclosing binder. -/
  inductive ScopedControl (ρ : Type) : Nat → Type where
    | stop {depth : Nat} : ScopedControl ρ depth
    | transfer {depth : Nat} (action : ActionOf ρ) (next : ScopedControl ρ depth) : ScopedControl ρ depth
    | choice {depth : Nat} (channel : Channel ρ) (label : String) (sorts : List String)
        (next : ScopedControl ρ depth) (rest : ScopedControlBranches ρ depth) : ScopedControl ρ depth
    | recursion {depth : Nat} (body : ScopedControl ρ (depth + 1)) : ScopedControl ρ depth
    | jump {depth : Nat} (index : Fin depth) : ScopedControl ρ depth

  inductive ScopedControlBranches (ρ : Type) : Nat → Type where
    | nil {depth : Nat} : ScopedControlBranches ρ depth
    | cons {depth : Nat} (label : String) (sorts : List String) (next : ScopedControl ρ depth)
        (rest : ScopedControlBranches ρ depth) : ScopedControlBranches ρ depth
end

mutual
  /-- Encode each transfer as a singleton choice, preserving the scope index. -/
  def ScopedControl.encode : {depth : Nat} → ScopedControl ρ depth → GlobalOf ρ depth
    | _, .stop => .end
    | _, .transfer action next =>
      .branch ⟨action.sender, action.receiver, action.distinct⟩ action.label action.payloads next.encode .nil
    | _, .choice channel label sorts next rest =>
      .branch channel label sorts next.encode rest.encode
    | _, .recursion body => .mu body.encode
    | _, .jump index => .var index

  def ScopedControlBranches.encode : {depth : Nat} → ScopedControlBranches ρ depth →
      Mpst.Scoped.Branches (Channel ρ) String String depth
    | _, .nil => .nil
    | _, .cons label sorts next rest => .cons label sorts next.encode rest.encode
end

end Mpst.Scribble
