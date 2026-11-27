import Mpst.Scribble.Control
import Mpst.Scribble.Syntax

namespace Mpst.Scribble

structure LoweredProtocol where
  name : String
  roles : List String
  type : GlobalType
  deriving Repr

private abbrev Scope := List (String × Bool)

private def guard (scope : Scope) : Scope :=
  scope.map fun (name, _) => (name, true)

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

private structure BranchHead where
  label : Identifier
  sorts : List String
  receiver : Identifier
  tail : List Interaction

private def branchHead (chooser : Identifier) : List Interaction → Except Diagnostic BranchHead
  | .transfer label payloads sender receivers :: tail => do
      if sender.text != chooser.text then
        throw ⟨sender.pos, s!"choice branch must start with a message from '{chooser.text}'"⟩
      return ⟨label, payloads.map (·.sort.text), ← unicast label receivers, tail⟩
  | _ => .error ⟨chooser.pos, "each choice branch must start with a message"⟩

private def lowerBlock (roles : List String) (protocolPos : Position) :
    Nat → Scope → Option Control → List Interaction → Except Diagnostic Control
  | _, _, after, [] => .ok (after.getD .stop)
  | 0, _, _, _ :: _ => .error ⟨protocolPos, "desugaring ran out of input budget"⟩
  | fuel + 1, scope, after, interaction :: rest => do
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
        let first :: others ← branches.mapM (branchHead chooser)
          | throw ⟨chooser.pos, "expected at least one choice branch"⟩
        checkRole roles first.receiver
        for branch in others do
          if branch.receiver.text != first.receiver.text then
            throw ⟨branch.receiver.pos, "choice branches must start with the same receiver"⟩
        checkDistinct ((first :: others).map (·.label)) "choice label"
        -- A branch's initial message guards recursion before that branch can reach the suffix.
        let scope := guard scope
        let after ← if rest.isEmpty then pure after
          else some <$> lowerBlock roles protocolPos fuel scope after rest
        let lowerBranch := fun (b : BranchHead) => do
          let body ← lowerBlock roles protocolPos fuel scope after b.tail
          pure (b.label.text, b.sorts, body)
        if h : chooser.text ≠ first.receiver.text then
          return .choice chooser.text first.receiver.text h (← lowerBranch first)
            (← others.mapM lowerBranch)
        else
          throw ⟨first.receiver.pos, "sender and receiver must be distinct"⟩
    | .recursion binder body =>
        if !rest.isEmpty || after.isSome then
          throw ⟨binder.pos, "recursion with a following continuation is not supported"⟩
        return .recursion (← lowerBlock roles protocolPos fuel ((binder.text, false) :: scope) none body)
    | .continue binder =>
        unless rest.isEmpty do
          throw ⟨binder.pos, "continue must end its block"⟩
        let some index := scope.findIdx? (fun binding => binding.1 == binder.text)
          | throw ⟨binder.pos, s!"unbound recursion variable '{binder.text}'"⟩
        unless (scope[index]?).any (·.2) do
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
def normalizeProtocol (protocol : Protocol) : Except Diagnostic Control := do
  checkDistinct protocol.roles "role"
  let roles := protocol.roles.map (·.text)
  -- The size includes every interaction nested in a block or branch.
  lowerBlock roles protocol.name.pos (blockCount protocol.body) [] none protocol.body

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
