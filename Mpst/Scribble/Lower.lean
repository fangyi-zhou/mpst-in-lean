import Mpst.Scribble.ScopedSubstitution
import Mpst.Scribble.Syntax
import Mpst.Scribble.Surface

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

structure BranchPosition where
  sender : Position
  receiver : Position
  label : Position

/- Resolve binders and sequencing before inspecting any choice heads. -/
mutual
  inductive Resolved : Nat → Type where
    | stop {d : Nat} : Resolved d
    | transfer {d : Nat} (action : Action) (next : Resolved d) : Resolved d
    | choice {d : Nat} (chooser : Identifier) (arms : Arms d) : Resolved d
    | recursion {d : Nat} (body : Resolved (d + 1)) : Resolved d
    | jump {d : Nat} (index : Fin d) : Resolved d

  inductive Arms : Nat → Type where
    | last {d : Nat} (pos : BranchPosition) (branch : Resolved d) : Arms d
    | cons {d : Nat} (pos : BranchPosition) (branch : Resolved d) (rest : Arms d) : Arms d
end

mutual
  def Resolved.source : {d : Nat} → Resolved d → Surface.Source d
    | _, .stop => .end
    | _, .jump index => .var index
    | _, .transfer action next => Surface.send action next.source
    | _, .recursion body => .mu body.source
    | _, .choice chooser arms => arms.source chooser.text

  /-- A singleton is grouping. Larger choices associate to the right. -/
  def Arms.source (chooser : String) : {d : Nat} → Arms d → Surface.Source d
    | _, .last _ branch => branch.source
    | _, .cons _ branch rest => Surface.choice chooser branch.source (rest.source chooser)
end

private def makeArms {d : Nat} (pos : BranchPosition) (first : Resolved d) :
    List (BranchPosition × Resolved d) → Arms d
  | [] => .last pos first
  | (nextPos, next) :: rest => .cons pos first (makeArms nextPos next rest)

open Surface (Translates)

private theorem encode_append {d : Nat} (xs ys : ScopedControlBranches d) :
    (xs.append ys).encode = Surface.append xs.encode ys.encode := by
  cases xs with
  | nil => rfl
  | cons _ _ _ rest =>
    simp only [ScopedControlBranches.append, ScopedControlBranches.encode, Surface.append, encode_append rest]

private theorem expose_translates {d fuel : Nat} {s : Surface.Source d} {c : ScopedControl d}
    {p : Scoped.Channel String} {l : String} {sorts : List String}
    {t : ScopedControl d} {rest : ScopedControlBranches d}
    (translated : Translates s c.encode) (seen : c.expose fuel = some (p, .cons l sorts t rest)) :
    Translates s (.branch p l sorts t.encode rest.encode) := by
  cases c with
  | stop | jump => simp [ScopedControl.expose] at seen
  | transfer | choice =>
    simp only [ScopedControl.expose, Option.some.injEq, Prod.mk.injEq, ScopedControlBranches.cons.injEq] at seen
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := seen
    exact translated
  | recursion body =>
    cases fuel with
    | zero => cases seen
    | succ fuel =>
      rw [ScopedControl.expose] at seen
      apply expose_translates (fuel := fuel) _ seen
      rw [ScopedControl.encode_unfold]
      exact translated.expose
termination_by fuel

private abbrev Checked {d : Nat} (s : Surface.Source d) :=
  {c : ScopedControl d // Translates s c.encode}

private structure Head {d : Nat} (chooser : String) (s : Surface.Source d) where
  receiverPos : Position
  channel : Scoped.Channel String
  sender : channel.sender = chooser
  label : String
  sorts : List String
  next : ScopedControl d
  rest : ScopedControlBranches d
  translated : Translates s (.branch channel label sorts next.encode rest.encode)

private def exposeBranch {d : Nat} {s : Surface.Source d} (fuel : Nat) (pos : BranchPosition)
    (chooser : String) (seen : List String) (checked : Checked s) :
    Except Diagnostic (Head chooser s × List String) := do
  match h : checked.val.expose fuel with
  | some (channel, .cons label sorts next rest) =>
    if sender : channel.sender = chooser then
      let seen ← checkLabels pos.label seen (.cons label sorts next rest)
      return (⟨pos.receiver, channel, sender, label, sorts, next, rest, expose_translates checked.property h⟩, seen)
    else throw ⟨pos.sender, s!"choice branch must start with a message from '{chooser}'"⟩
  | _ => throw ⟨pos.label, "each choice branch must start with a message after unfolding"⟩

private def Head.join {d : Nat} {s t : Surface.Source d} {chooser : String}
    (left : Head chooser s) (right : Head chooser t) :
    Except Diagnostic (Head chooser (Surface.choice chooser s t)) := do
  if same : right.channel = left.channel then
    let tail := ScopedControlBranches.cons right.label right.sorts right.next right.rest
    return ⟨left.receiverPos, left.channel, left.sender, left.label, left.sorts, left.next, left.rest.append tail, by
      rw [encode_append]
      have other := right.translated
      rw [same] at other
      rw [show Surface.choice chooser s t = Surface.choice left.channel.sender s t from
        congrArg (fun p => Surface.choice p s t) left.sender.symm]
      exact Translates.join left.translated other⟩
  else throw ⟨right.receiverPos, "choice branches must start with the same receiver"⟩

mutual
  private def Resolved.compile (fuel : Nat) :
      {d : Nat} → (s : Resolved d) → Except Diagnostic (Checked s.source)
    | _, .stop => .ok ⟨.stop, .stop⟩
    | _, .jump i => .ok ⟨.jump i, .jump i⟩
    | _, .transfer a next => do
      let tail ← next.compile fuel
      return ⟨.transfer a tail.val, .send a tail.property⟩
    | _, .recursion body => do
      let inner ← body.compile fuel
      return ⟨.recursion inner.val, .loop inner.property⟩
    | _, .choice chooser arms => do
      let head ← arms.compile fuel chooser.text []
      return ⟨.choice head.channel head.label head.sorts head.next head.rest, head.translated⟩

  private def Arms.compile (fuel : Nat) (chooser : String) (seen : List String) :
      {d : Nat} → (arms : Arms d) → Except Diagnostic (Head chooser (arms.source chooser))
    | _, .last pos branch => do
      let (head, _) ← exposeBranch fuel pos chooser seen (← branch.compile fuel)
      return head
    | _, .cons pos branch rest => do
      let (head, seen) ← exposeBranch fuel pos chooser seen (← branch.compile fuel)
      let tail ← rest.compile fuel chooser seen
      head.join tail
end

private def resolveBlock (roles : List String) (protocolPos : Position) :
    Nat → {depth : Nat} → Scope depth → Option (Resolved depth) → List Interaction →
      Except Diagnostic (Resolved depth)
  | _, _, _, after, [] => .ok (after.getD .stop)
  | 0, _, _, _, _ :: _ => .error ⟨protocolPos, "desugaring ran out of input budget"⟩
  | fuel + 1, _, scope, after, interaction :: rest => do
    match interaction with
    | .transfer label payloads sender receivers =>
        let receiver ← unicast label receivers
        checkRole roles sender
        checkRole roles receiver
        if h : sender.text ≠ receiver.text then
          let next ← resolveBlock roles protocolPos fuel (guard scope) after rest
          return .transfer ⟨sender.text, receiver.text, h, label.text, payloads.map (·.sort.text)⟩ next
        else
          throw ⟨receiver.pos, "sender and receiver must be distinct"⟩
    | .choice chooser branches =>
        checkRole roles chooser
        -- Only fall-through paths reach this suffix, after a visible guard.
        let suffix ← if rest.isEmpty then pure after
          else some <$> resolveBlock roles protocolPos fuel (guard scope) after rest
        let arms ← branches.mapM fun branch => do
          let pos : BranchPosition ← match branch with
            | [] => throw ⟨chooser.pos, "each choice branch must start with a message"⟩
            | .transfer label _ sender [receiver] :: _ => pure ⟨sender.pos, receiver.pos, label.pos⟩
            | .choice name _ :: _ | .recursion name _ :: _ | .continue name :: _ | .call name _ :: _ =>
              pure ⟨name.pos, name.pos, name.pos⟩
            | .transfer label _ _ _ :: _ => pure ⟨label.pos, label.pos, label.pos⟩
          return (pos, ← resolveBlock roles protocolPos fuel scope suffix branch)
        let (pos, first) :: others := arms
          | throw ⟨chooser.pos, "expected at least one choice branch"⟩
        return .choice chooser (makeArms pos first others)
    | .recursion binder body =>
        if !rest.isEmpty || after.isSome then
          throw ⟨binder.pos, "recursion with a following continuation is not supported"⟩
        let extended := Fin.cases (binder.text, false) scope
        return .recursion (← resolveBlock roles protocolPos fuel extended none body)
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
def resolveProtocol (protocol : Protocol) : Except Diagnostic (Resolved 0) := do
  checkDistinct protocol.roles "role"
  let roles := protocol.roles.map (·.text)
  -- The size includes every interaction nested in a block or branch.
  resolveBlock roles protocol.name.pos (blockCount protocol.body) Fin.elim0 none protocol.body

/-- Normalise directed choices only after resolving the source program. -/
def normalizeProtocol (protocol : Protocol) : Except Diagnostic (ScopedControl 0) := do
  let resolved ← resolveProtocol protocol
  let checked ← resolved.compile (blockCount protocol.body)
  return checked.val

theorem normalizeProtocol_translates {protocol : Protocol} {control : ScopedControl 0}
    (success : normalizeProtocol protocol = .ok control) :
    ∃ resolved, resolveProtocol protocol = .ok resolved ∧ Translates resolved.source control.encode := by
  unfold normalizeProtocol at success
  cases found : resolveProtocol protocol with
  | error => rw [found] at success; cases success
  | ok resolved =>
    rw [found] at success
    change (resolved.compile (blockCount protocol.body) >>= fun checked => Except.ok checked.val) =
      Except.ok control at success
    cases built : resolved.compile (blockCount protocol.body) with
    | error => rw [built] at success; cases success
    | ok checked =>
      rw [built] at success
      have same : checked.val = control := Except.ok.inj success
      exact ⟨resolved, rfl, same ▸ checked.property⟩

/-- Lower the guarded, single-receiver fragment of a Scribble global protocol. -/
def lowerProtocol (protocol : Protocol) : Except Diagnostic LoweredProtocol := do
  let control ← normalizeProtocol protocol
  return ⟨protocol.name.text, protocol.roles.map (·.text), control.encode⟩

/-- Source traces are defined by resolving names and sequencing alone.
No projection, choice normalisation or global type appears in this definition. -/
def Protocol.Traces (protocol : Protocol) (actions : List Action) : Prop :=
  ∃ resolved, resolveProtocol protocol = .ok resolved ∧
    ∃ final, Run Surface.Step actions resolved.source final

/-- Successful lowering constructs a strong synchronous bisimulation witness
between the pre-normalisation program and the generated global type. -/
theorem lowerProtocol_translates {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered) :
    ∃ resolved, resolveProtocol protocol = .ok resolved ∧ Translates resolved.source lowered.type := by
  unfold lowerProtocol at success
  cases normalized : normalizeProtocol protocol with
  | error => rw [normalized] at success; cases success
  | ok control =>
    rw [normalized] at success
    cases success
    exact normalizeProtocol_translates normalized

theorem lowerProtocol_surface_trace_iff {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered) (actions : List Action) :
    protocol.Traces actions ↔ ∃ final, Run Scoped.Global.Step actions lowered.type final := by
  obtain ⟨resolved, found, related⟩ := lowerProtocol_translates success
  rw [← related.traces_iff]
  simp [Protocol.Traces, found]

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
