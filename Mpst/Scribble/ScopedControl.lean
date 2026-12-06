import Mpst.Communication
import Mpst.Scoped.Global

namespace Mpst.Scribble

open Mpst.Scoped (Channel)

abbrev Action := Mpst.Communication String String String

abbrev ScopedGlobalType := Mpst.Scoped.Global String String String

mutual
  /-- Resolved Scribble control with a variable only for an enclosing binder. -/
  inductive ScopedControl : Nat → Type where
    | stop {depth : Nat} : ScopedControl depth
    | transfer {depth : Nat} (action : Action) (next : ScopedControl depth) : ScopedControl depth
    | choice {depth : Nat} (channel : Channel String) (label : String) (sorts : List String)
        (next : ScopedControl depth) (rest : ScopedControlBranches depth) : ScopedControl depth
    | recursion {depth : Nat} (body : ScopedControl (depth + 1)) : ScopedControl depth
    | jump {depth : Nat} (index : Fin depth) : ScopedControl depth

  inductive ScopedControlBranches : Nat → Type where
    | nil {depth : Nat} : ScopedControlBranches depth
    | cons {depth : Nat} (label : String) (sorts : List String) (next : ScopedControl depth)
        (rest : ScopedControlBranches depth) : ScopedControlBranches depth
end

mutual
  /-- Encode each transfer as a singleton choice, preserving the scope index. -/
  def ScopedControl.encode : {depth : Nat} → ScopedControl depth → ScopedGlobalType depth
    | _, .stop => .end
    | _, .transfer action next =>
      .branch ⟨action.sender, action.receiver, action.distinct⟩ action.label action.payloads next.encode .nil
    | _, .choice channel label sorts next rest =>
      .branch channel label sorts next.encode rest.encode
    | _, .recursion body => .mu body.encode
    | _, .jump index => .var index

  def ScopedControlBranches.encode : {depth : Nat} → ScopedControlBranches depth →
      Mpst.Scoped.Branches (Channel String) String String depth
    | _, .nil => .nil
    | _, .cons label sorts next rest => .cons label sorts next.encode rest.encode
end

end Mpst.Scribble
