import Mpst.Scribble.ScopedSubstitution
import Mpst.Scribble.Syntax

namespace Mpst.Scribble

structure LoweredProtocol where
  name : String
  roles : List String
  type : ScopedGlobalType 0
  deriving Repr

private abbrev Scope (depth : Nat) := Fin depth → String × Bool

private def guard {depth : Nat} (scope : Scope depth) : Scope depth :=
  fun index => ((scope index).1, true)

private def lookupBinder (name : String) :
    {depth : Nat} → Scope depth → Option (Fin depth × Bool)
  | 0, _ => none
  | _ + 1, scope =>
    let (nearest, guarded) := scope 0
    if name == nearest then some (0, guarded)
    else (lookupBinder name (fun index => scope index.succ)).map fun (index, guarded) =>
      (index.succ, guarded)

private def ensureFresh (seen : List String) (name : Identifier) (kind : String) :
    Except Diagnostic Unit := do
  if seen.contains name.text then
    throw ⟨name.pos, s!"duplicate {kind} '{name.text}'"⟩

private def checkDistinct (names : List Identifier) (kind : String) :
    Except Diagnostic Unit := do
  let mut seen := []
  for name in names do
    ensureFresh seen name kind
    seen := name.text :: seen

private def checkRole (roles : List String) (role : Identifier) : Except Diagnostic Unit :=
  unless roles.contains role.text do
    throw ⟨role.pos, s!"undeclared role '{role.text}'"⟩

private def unicast (label : Identifier) (receivers : List Identifier) :
    Except Diagnostic Identifier :=
  match receivers with
  | [receiver] => .ok receiver
  | _ => .error ⟨label.pos, "expected a single receiver when lowering to MPST"⟩

/-- Inspect only leading binders. Each unfolding substitutes the original
loop in its own continuations, leaving enclosing binders in scope. -/
def ScopedControl.expose : Nat → ScopedControl depth →
    Option (Scoped.Channel String × ScopedControlBranches depth)
  | _, .transfer action next =>
    some (⟨action.sender, action.receiver, action.distinct⟩, .cons action.label action.payloads next .nil)
  | _, .choice channel label sorts next rest => some (channel, .cons label sorts next rest)
  | fuel + 1, .recursion body => body.unfold.expose fuel
  | _, _ => none

def ScopedControlBranches.append (left right : ScopedControlBranches depth) : ScopedControlBranches depth :=
  match left with
  | .nil => right
  | .cons label sorts next rest => .cons label sorts next (rest.append right)

def ScopedControlBranches.flatten (menus : List (ScopedControlBranches depth)) : ScopedControlBranches depth :=
  menus.foldr append .nil

private def checkLabels (pos : Position) (seen : List String) :
    ScopedControlBranches depth → Except Diagnostic (List String)
  | .nil => pure seen
  | .cons label _ _ rest => do
    ensureFresh seen ⟨label, pos⟩ "choice label"
    checkLabels pos (label :: seen) rest

private structure BranchHead (depth : Nat) where
  channel : Scoped.Channel String
  menu : ScopedControlBranches depth
  senderPos : Position
  receiverPos : Position
  labelPos : Position

private def buildChoice {depth : Nat} (pos : Position) (channel : Scoped.Channel String) :
    ScopedControlBranches depth → Except Diagnostic (ScopedControl depth)
  | .nil => .error ⟨pos, "expected a nonempty choice"⟩
  | .cons label sorts next rest => .ok (.choice channel label sorts next rest)

private def directedChoice {depth : Nat} (chooser : Identifier) (heads : List (BranchHead depth)) :
    Except Diagnostic (ScopedControl depth) := do
  let first :: _ := heads
    | throw ⟨chooser.pos, "expected at least one choice branch"⟩
  let channel := first.channel
  let mut seen := []
  for head in heads do
    if head.channel.sender != chooser.text then
      throw ⟨head.senderPos, s!"choice branch must start with a message from '{chooser.text}'"⟩
    if head.channel.receiver != channel.receiver then
      throw ⟨head.receiverPos, "choice branches must start with the same receiver"⟩
    seen ← checkLabels head.labelPos seen head.menu
  buildChoice chooser.pos channel (ScopedControlBranches.flatten (heads.map (·.menu)))

private def lowerBlock (roles : List String) (protocolPos : Position) :
    Nat → {depth : Nat} → Scope depth → Option (ScopedControl depth) → List Interaction →
      Except Diagnostic (ScopedControl depth)
  | _, _, _, after, [] => .ok (after.getD .stop)
  | 0, _, _, _, _ :: _ => .error ⟨protocolPos, "desugaring ran out of input budget"⟩
  | fuel + 1, _, scope, after, interaction :: rest => do
    match interaction with
    | .transfer label payloads sender receivers =>
        let receiver ← unicast label receivers
        checkRole roles sender
        checkRole roles receiver
        if h : sender.text ≠ receiver.text then
          let next ← lowerBlock roles protocolPos fuel (guard scope) after rest
          return .transfer ⟨sender.text, receiver.text, h, label.text, payloads.map (·.sort.text)⟩ next
        else
          throw ⟨receiver.pos, "sender and receiver must be distinct"⟩
    | .choice chooser branches =>
        checkRole roles chooser
        -- Only fall-through paths reach this suffix, after a visible guard.
        let suffix ← if rest.isEmpty then pure after
          else some <$> lowerBlock roles protocolPos fuel (guard scope) after rest
        let heads : List (BranchHead _) ← branches.mapM fun branch => do
          let (senderPos, receiverPos, labelPos) ← match branch with
            | [] => throw ⟨chooser.pos, "each choice branch must start with a message"⟩
            | .transfer label _ sender [receiver] :: _ => pure (sender.pos, receiver.pos, label.pos)
            | .choice name _ :: _ | .recursion name _ :: _ | .continue name :: _ =>
              pure (name.pos, name.pos, name.pos)
            | _ => pure (chooser.pos, chooser.pos, chooser.pos)
          let source ← lowerBlock roles protocolPos fuel scope suffix branch
          let some (channel, menu) := source.expose fuel
            | throw ⟨labelPos, "each choice branch must start with a message after unfolding"⟩
          return ⟨channel, menu, senderPos, receiverPos, labelPos⟩
        directedChoice chooser heads
    | .recursion binder body =>
        if !rest.isEmpty || after.isSome then
          throw ⟨binder.pos, "recursion with a following continuation is not supported"⟩
        let extended := Fin.cases (binder.text, false) scope
        return .recursion (← lowerBlock roles protocolPos fuel extended none body)
    | .continue binder =>
        unless rest.isEmpty do
          throw ⟨binder.pos, "continue must end its block"⟩
        let some (index, guarded) := lookupBinder binder.text scope
          | throw ⟨binder.pos, s!"unbound recursion variable '{binder.text}'"⟩
        unless guarded do
          throw ⟨binder.pos, s!"unguarded recursion variable '{binder.text}'"⟩
        return .jump index
    | .call protocol _ =>
        throw ⟨protocol.pos, "subprotocol calls are not supported by desugaring"⟩

mutual
  private def interactionCount : Interaction → Nat
    | .choice _ branches => 1 + branchCount branches
    | .recursion _ body => 1 + blockCount body
    | _ => 1

  private def blockCount : List Interaction → Nat
    | [] => 0
    | item :: rest => interactionCount item + blockCount rest

  private def branchCount : List (List Interaction) → Nat
    | [] => 0
    | first :: rest => blockCount first + branchCount rest
end

/-- Resolve role and recursion names and attach the shared sequence suffix
to each branch that falls through. A jump ends its own block. -/
def normalizeProtocol (protocol : Protocol) : Except Diagnostic (ScopedControl 0) := do
  checkDistinct protocol.roles "role"
  let roles := protocol.roles.map (·.text)
  -- The size includes every interaction nested in a block or branch.
  lowerBlock roles protocol.name.pos (blockCount protocol.body) Fin.elim0 none protocol.body

/-- Lower the guarded, single-receiver fragment of a Scribble global protocol. -/
def lowerProtocol (protocol : Protocol) : Except Diagnostic LoweredProtocol := do
  let control ← normalizeProtocol protocol
  return ⟨protocol.name.text, protocol.roles.map (·.text), control.encode⟩

/-- Lower a self-contained Scribble document. Payload sorts remain opaque names. -/
def lower (document : Document) : Except Diagnostic (List LoweredProtocol) := do
  if let first :: _ := document.imports then
    throw ⟨first.target.pos, "import resolution is not supported by desugaring"⟩
  if let some decl := document.externals.find? (·.isSignature) then
    throw ⟨decl.alias.pos, "signature resolution is not supported by desugaring"⟩
  checkDistinct (document.externals.map (·.alias)) "external alias"
  checkDistinct (document.protocols.map (·.name)) "protocol"
  document.protocols.mapM lowerProtocol

end Mpst.Scribble
