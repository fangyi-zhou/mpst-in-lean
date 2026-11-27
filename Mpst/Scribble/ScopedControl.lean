import Mpst.Scribble.Control
import Mpst.Scoped.Global

namespace Mpst.Scribble

open Mpst.Scoped (Channel)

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

mutual
  /-- Interpret the scoped control in the existing Scribble reduction model. -/
  def ScopedControl.erase : {depth : Nat} → ScopedControl depth → Control
    | _, .stop => .stop
    | _, .transfer action next => .transfer action next.erase
    | _, .choice channel label sorts next rest =>
      .choice channel.sender channel.receiver channel.distinct (label, sorts, next.erase) rest.erase
    | _, .recursion body => .recursion body.erase
    | _, .jump index => .jump index.val

  def ScopedControlBranches.erase : {depth : Nat} → ScopedControlBranches depth →
      List Control.Alternative
    | _, .nil => []
    | _, .cons label sorts next rest => (label, sorts, next.erase) :: rest.erase
end

mutual
  theorem ScopedControl.erase_encode : ∀ {depth : Nat} (term : ScopedControl depth),
      Mpst.Scoped.Global.erase term.encode = term.erase.encode
    | _, .stop => rfl
    | _, .transfer action next => by
      simp only [ScopedControl.encode, ScopedControl.erase, Mpst.Scoped.Global.erase,
        Mpst.Scoped.Global.eraseBranches, Control.encode, Global.message, ScopedControl.erase_encode next]
    | _, .choice channel label sorts next rest => by
      simp only [ScopedControl.encode, ScopedControl.erase, Mpst.Scoped.Global.erase, Control.encode,
        Control.encodeAlternative, ScopedControl.erase_encode next, ScopedControlBranches.erase_encode rest]
    | _, .recursion body => by
      simp only [ScopedControl.encode, ScopedControl.erase, Mpst.Scoped.Global.erase, Control.encode,
        ScopedControl.erase_encode body]
    | _, .jump index => rfl

  theorem ScopedControlBranches.erase_encode : ∀ {depth : Nat} (rest : ScopedControlBranches depth),
      Mpst.Scoped.Global.eraseBranches rest.encode = Control.encodeAlternatives rest.erase
    | _, .nil => rfl
    | _, .cons label sorts next rest => by
      simp only [ScopedControlBranches.encode, ScopedControlBranches.erase, Mpst.Scoped.Global.eraseBranches,
        Control.encodeAlternatives, Control.encodeAlternative, ScopedControl.erase_encode next,
        ScopedControlBranches.erase_encode rest]
end

end Mpst.Scribble
