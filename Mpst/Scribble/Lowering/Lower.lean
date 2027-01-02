import Mpst.Scribble.Lowering.Graph
import Mpst.Scribble.Lowering.ScopedSubstitution
import Mpst.Scribble.Lowering.Calls
import Mpst.Scribble.Semantics.Surface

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

variable {ρ : Type}

/-- Inspect only leading binders. Each unfolding substitutes the original
loop in its own continuations, leaving enclosing binders in scope. -/
def ScopedControl.expose : Nat → ScopedControl ρ depth →
    Option (Scoped.Channel ρ × ScopedControlBranches ρ depth)
  | _, .transfer action next =>
    some (⟨action.sender, action.receiver, action.distinct⟩, .cons action.label action.payloads next .nil)
  | _, .choice channel label sorts next rest => some (channel, .cons label sorts next rest)
  | fuel + 1, .recursion body => body.unfold.expose fuel
  | _, _ => none

def ScopedControlBranches.append (left right : ScopedControlBranches ρ depth) : ScopedControlBranches ρ depth :=
  match left with
  | .nil => right
  | .cons label sorts next rest => .cons label sorts next (rest.append right)

def ScopedControlBranches.flatten (menus : List (ScopedControlBranches ρ depth)) : ScopedControlBranches ρ depth :=
  menus.foldr append .nil

private def checkLabels (pos : Position) (seen : List String) :
    ScopedControlBranches ρ depth → Except Diagnostic (List String)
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
  inductive Resolved (ρ : Type) : Nat → Type where
    | stop {d : Nat} : Resolved ρ d
    | transfer {d : Nat} (action : ActionOf ρ) (next : Resolved ρ d) : Resolved ρ d
    | choice {d : Nat} (chooser : ρ) (arms : Arms ρ d) : Resolved ρ d
    | recursion {d : Nat} (body : Resolved ρ (d + 1)) : Resolved ρ d
    | jump {d : Nat} (index : Fin d) : Resolved ρ d

  inductive Arms (ρ : Type) : Nat → Type where
    | last {d : Nat} (pos : BranchPosition) (branch : Resolved ρ d) : Arms ρ d
    | cons {d : Nat} (pos : BranchPosition) (branch : Resolved ρ d) (rest : Arms ρ d) : Arms ρ d
end

mutual
  def Resolved.source : {d : Nat} → Resolved ρ d → Surface.SourceOf ρ d
    | _, .stop => .end
    | _, .jump index => .var index
    | _, .transfer action next => Surface.send action next.source
    | _, .recursion body => .mu body.source
    | _, .choice chooser arms => arms.source chooser

  /-- A singleton is grouping. Larger choices associate to the right. -/
  def Arms.source (chooser : ρ) : {d : Nat} → Arms ρ d → Surface.SourceOf ρ d
    | _, .last _ branch => branch.source
    | _, .cons _ branch rest => Surface.choice chooser branch.source (rest.source chooser)
end

private def makeArms {d : Nat} (pos : BranchPosition) (first : Resolved ρ d) :
    List (BranchPosition × Resolved ρ d) → Arms ρ d
  | [] => .last pos first
  | (nextPos, next) :: rest => .cons pos first (makeArms nextPos next rest)

open Surface (Translates)

private theorem encode_append {d : Nat} (xs ys : ScopedControlBranches ρ d) :
    (xs.append ys).encode = Surface.append xs.encode ys.encode := by
  cases xs with
  | nil => rfl
  | cons _ _ _ rest =>
    simp only [ScopedControlBranches.append, ScopedControlBranches.encode, Surface.append, encode_append rest]

private theorem expose_translates {d fuel : Nat} {s : Surface.SourceOf ρ d} {c : ScopedControl ρ d}
    {p : Scoped.Channel ρ} {l : String} {sorts : List String}
    {t : ScopedControl ρ d} {rest : ScopedControlBranches ρ d}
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

private abbrev Checked {d : Nat} (s : Surface.SourceOf ρ d) :=
  {c : ScopedControl ρ d // Translates s c.encode}

private structure Head {d : Nat} (chooser : ρ) (s : Surface.SourceOf ρ d) where
  receiverPos : Position
  channel : Scoped.Channel ρ
  sender : channel.sender = chooser
  label : String
  sorts : List String
  next : ScopedControl ρ d
  rest : ScopedControlBranches ρ d
  translated : Translates s (.branch channel label sorts next.encode rest.encode)

private inductive DirectError where
  | invalid (diagnostic : Diagnostic)
  | blocked (pos : Position)

variable [DecidableEq ρ] [ToString ρ]

private def exposeBranch {d : Nat} {s : Surface.SourceOf ρ d} (fuel : Nat) (pos : BranchPosition)
    (chooser : ρ) (seen : List String) (checked : Checked s) :
    Except DirectError (Head chooser s × List String) := do
  match h : checked.val.expose fuel with
  | some (channel, .cons label sorts next rest) =>
    if sender : channel.sender = chooser then
      let seen ← (checkLabels pos.label seen (.cons label sorts next rest)).mapError DirectError.invalid
      return (⟨pos.receiver, channel, sender, label, sorts, next, rest, expose_translates checked.property h⟩, seen)
    else throw (.invalid ⟨pos.sender, s!"choice branch must start with a message from '{chooser}'"⟩)
  | _ => throw (.blocked pos.label)

private def Head.join {d : Nat} {s t : Surface.SourceOf ρ d} {chooser : ρ}
    (left : Head chooser s) (right : Head chooser t) :
    Except DirectError (Head chooser (Surface.choice chooser s t)) := do
  if same : right.channel = left.channel then
    let tail := ScopedControlBranches.cons right.label right.sorts right.next right.rest
    return ⟨left.receiverPos, left.channel, left.sender, left.label, left.sorts, left.next, left.rest.append tail, by
      rw [encode_append]
      have other := right.translated
      rw [same] at other
      rw [show Surface.choice chooser s t = Surface.choice left.channel.sender s t from
        congrArg (fun p => Surface.choice p s t) left.sender.symm]
      exact Translates.join left.translated other⟩
  else throw (.invalid ⟨right.receiverPos, "choice branches must start with the same receiver"⟩)

mutual
  private def Resolved.compile (fuel : Nat) :
      {d : Nat} → (s : Resolved ρ d) → Except DirectError (Checked s.source)
    | _, .stop => .ok ⟨.stop, .stop⟩
    | _, .jump i => .ok ⟨.jump i, .jump i⟩
    | _, .transfer a next => do
      let tail ← next.compile fuel
      return ⟨.transfer a tail.val, .send a tail.property⟩
    | _, .recursion body => do
      let inner ← body.compile fuel
      return ⟨.recursion inner.val, .loop inner.property⟩
    | _, .choice chooser arms => do
      let head ← arms.compile fuel chooser []
      return ⟨.choice head.channel head.label head.sorts head.next head.rest, head.translated⟩

  private def Arms.compile (fuel : Nat) (chooser : ρ) (seen : List String) :
      {d : Nat} → (arms : Arms ρ d) → Except DirectError (Head chooser (arms.source chooser))
    | _, .last pos branch => do
      let (head, _) ← exposeBranch fuel pos chooser seen (← branch.compile fuel)
      return head
    | _, .cons pos branch rest => do
      let (head, seen) ← exposeBranch fuel pos chooser seen (← branch.compile fuel)
      let tail ← rest.compile fuel chooser seen
      head.join tail
end


namespace Graph

open Surface Scoped

local instance : DecidableEq (ActionOf ρ) := by
  intro a b
  cases a; cases b
  simp only [Communication.mk.injEq]
  infer_instance

deriving instance DecidableEq for Node

private structure MenuHead {d : Nat} (env : Fin d → SourceOf ρ 0) (s : SourceOf ρ 0) where
  channel : Channel ρ
  label : String
  sorts : List String
  next : ScopedControl ρ d
  rest : ScopedControlBranches ρ d
  proof : Frontier (Models env) s (.branch channel label sorts next.encode rest.encode)

variable {d : Nat} {env : Fin d → SourceOf ρ 0} {s t : SourceOf ρ 0}

private def join (pos : Position) (p : ρ) (x : MenuHead env s) (y : MenuHead env t) :
    Except Diagnostic (MenuHead env (choice p s t)) := do
  if sender : x.channel.sender = p ∧ y.channel.sender = p then
    if same : y.channel = x.channel then
      let tail := ScopedControlBranches.cons y.label y.sorts y.next y.rest
      let _ ← checkLabels pos [] (.cons x.label x.sorts x.next (x.rest.append tail))
      return ⟨x.channel, x.label, x.sorts, x.next, x.rest.append tail, by
        rw [encode_append]
        have other := y.proof
        rw [same] at other
        rw [← sender.1]
        exact .join x.proof other⟩
    else throw ⟨pos, "choice branches must start with the same receiver"⟩
  else throw ⟨pos, s!"choice branch must start with a message from '{p}'"⟩

private abbrev Result (env : Fin d → SourceOf ρ 0) (s : SourceOf ρ 0) :=
  {c : ScopedControl ρ d // Models env s c.encode}

/-- Follow structural edges without allocating a binder. Only a transfer
can call the continuation compiler, so every generated back edge is guarded. -/
private def expose (pos : Position) (env : Fin d → SourceOf ρ 0)
    (visit : (s : SourceOf ρ 0) → Except Diagnostic (Result env s)) :
    Nat → (s : SourceOf ρ 0) → Except Diagnostic (MenuHead env s)
  | 0, _ => .error ⟨pos, "unguarded cycle while exposing a choice"⟩
  | n+1, .mu body => do
    let h ← expose pos env visit n body.unfold
    return ⟨h.channel, h.label, h.sorts, h.next, h.rest, .expand h.proof⟩
  | _+1, .branch (.send a) () [] next .nil => do
    let child ← visit next
    return ⟨Global.channel a, a.label, a.payloads, child.val, .nil, .send a child.property⟩
  | n+1, .branch (.choice p) () [] left (.cons () [] right .nil) => do
    join pos p (← expose pos env visit n left) (← expose pos env visit n right)
  | _+1, _ => .error ⟨pos, "each choice branch must start with a message after unfolding"⟩

private def lookup (s : SourceOf ρ 0) :
    {d : Nat} → (env : Fin d → SourceOf ρ 0) → Option {i // env i = s}
  | 0, _ => none
  | _+1, env =>
    if h : env 0 = s then some ⟨0, h⟩
    else (lookup s (fun i => env i.succ)).map fun i => ⟨i.val.succ, i.property⟩

/-- Closed residuals are graph vertices. The path to the current vertex
is exactly the de Bruijn context of the generated type. -/
private def visit (pos : Position) (bound : Nat) :
    Nat → {d : Nat} → (env : Fin d → SourceOf ρ 0) → (s : SourceOf ρ 0) →
      Except Diagnostic (Result env s)
  | _, _, _, .end => .ok ⟨.stop, .stop⟩
  | 0, _, _, _ => .error ⟨pos, "recursive choice traversal exceeded the source size"⟩
  | n+1, _, env, s => do
    if let some ⟨i, same⟩ := lookup s env then
      return ⟨.jump i, by rw [← same]; exact .jump i⟩
    else
      let h ← expose pos (Fin.cases s env) (visit pos bound n _) bound s
      return ⟨.recursion (.choice h.channel h.label h.sorts h.next h.rest),
        .bind h.proof (fun _ _ => id)⟩

/-- A singleton choice is erased by Arms.source. Check its annotation
before erasure too, including when a jump exposes another choice. -/
private def owner : {d : Nat} → (Fin d → Option ρ) → Resolved ρ d → Option ρ
  | _, _, .stop => none
  | _, _, .transfer a _ => some a.sender
  | _, _, .choice p _ => some p
  | _, env, .jump i => env i
  | _, env, .recursion b => owner (Fin.cases none env) b

mutual
  private def validate : {d : Nat} → (Fin d → Option ρ) → Resolved ρ d → Except Diagnostic Unit
    | _, _, .stop | _, _, .jump _ => pure ()
    | _, env, .transfer _ next => validate env next
    | _, env, .recursion b => validate (Fin.cases (owner env (.recursion b)) env) b
    | _, env, .choice p arms => validateArms env p arms

  private def validateArms : {d : Nat} → (Fin d → Option ρ) → ρ → Arms ρ d →
      Except Diagnostic Unit
    | _, env, p, .last pos b => do
      unless owner env b == some p do
        throw ⟨pos.sender, s!"choice branch must start with a message from '{p}'"⟩
      validate env b
    | _, env, p, .cons _ b rest => do
      validate env b
      validateArms env p rest
end

end Graph

private def resolveBlock (roles : List String) (protocolPos : Position) :
    Nat → {depth : Nat} → Scope depth → Option (Resolved String depth) → List Interaction →
      Except Diagnostic (Resolved String depth)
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
        return .choice chooser.text (makeArms pos first others)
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
        throw ⟨protocol.pos, "expand protocol calls with Document.expandCalls before resolution"⟩

open Calls (blockCount)

/-- Resolve role and recursion names and attach the shared sequence suffix
to each branch that falls through. A jump ends its own block. -/
def resolveProtocol (protocol : Protocol) : Except Diagnostic (Resolved String 0) := do
  checkDistinct protocol.roles "role"
  let roles := protocol.roles.map (·.text)
  -- The size includes every interaction nested in a block or branch.
  resolveBlock roles protocol.name.pos (blockCount protocol.body) Fin.elim0 none protocol.body


/-- The direct translation keeps the original binder layout. Graph
reification may instead place a loop at a different communication. -/
def Translation (s : Surface.SourceOf ρ 0) (g : GlobalOf ρ 0) : Prop :=
  Translates s g ∨ Surface.Corresponds s g

section
omit [DecidableEq ρ] [ToString ρ]
namespace Translation

variable {s t : Surface.SourceOf ρ 0} {g target : GlobalOf ρ 0} {a : ActionOf ρ}

theorem forward (rel : Translation s g) (step : Surface.Step a s t) :
    ∃ next, Scoped.Global.Step a g next ∧ Translation t next := by
  rcases rel with direct | graph
  · obtain ⟨_, moved, next⟩ := direct.forward step
    exact ⟨_, moved, .inl next⟩
  · obtain ⟨_, moved, next⟩ := graph.forward step
    exact ⟨_, moved, .inr next⟩

theorem backward (rel : Translation s g) (step : Scoped.Global.Step a g target) :
    ∃ next, Surface.Step a s next ∧ Translation next target := by
  rcases rel with direct | graph
  · obtain ⟨_, moved, next⟩ := direct.backward step
    exact ⟨_, moved, .inl next⟩
  · obtain ⟨_, moved, next⟩ := graph.backward step
    exact ⟨_, moved, .inr next⟩

theorem traces_iff (rel : Translation s g) (actions : List (ActionOf ρ)) :
    (∃ t, Run Surface.Step actions s t) ↔ ∃ target, Run Scoped.Global.Step actions g target :=
  rel.elim (·.traces_iff actions) (·.traces_iff actions)

end Translation
end

private def normalize (size : Nat) (r : Resolved ρ 0) :
    Except Diagnostic {c : ScopedControl ρ 0 // Translation r.source c.encode} := do
  match r.compile size with
  | .ok c => return ⟨c.val, .inl c.property⟩
  | .error (.invalid err) => throw err
  | .error (.blocked pos) =>
    Graph.validate Fin.elim0 r
    let c ← Graph.visit pos (size+1) (size+1) Fin.elim0 r.source
    return ⟨c.val, .inr c.property.sound⟩

def normalizeResolved (p : Protocol) (s : Resolved ρ 0) :=
  normalize (blockCount p.body) s

/-- Normalise directed choices only after resolving the source program. -/
def normalizeProtocol (protocol : Protocol) : Except Diagnostic (ScopedControl String 0) := do
  let resolved ← resolveProtocol protocol
  let checked ← normalize (blockCount protocol.body) resolved
  return checked.val

theorem normalizeProtocol_translates {protocol : Protocol} {control : ScopedControl String 0}
    (success : normalizeProtocol protocol = .ok control) :
    ∃ resolved, resolveProtocol protocol = .ok resolved ∧ Translation resolved.source control.encode := by
  unfold normalizeProtocol at success
  cases found : resolveProtocol protocol with
  | error => rw [found] at success; cases success
  | ok resolved =>
    rw [found] at success
    change (normalize (blockCount protocol.body) resolved >>= fun checked => Except.ok checked.val) =
      Except.ok control at success
    cases built : normalize (blockCount protocol.body) resolved with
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
    ∃ resolved, resolveProtocol protocol = .ok resolved ∧ Translation resolved.source lowered.type := by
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

/-- Validate document-level declarations before either lowering path. -/
def checkDocument (document : Document) : Except Diagnostic Unit := do
  if let first :: _ := document.imports then
    throw ⟨first.target.pos, "import resolution is not supported by desugaring"⟩
  if let some decl := document.externals.find? (·.isSignature) then
    throw ⟨decl.alias.pos, "signature resolution is not supported by desugaring"⟩
  checkDistinct (document.externals.map (·.alias)) "external alias"
  checkDistinct (document.protocols.map (·.name)) "protocol"

/-- Inline document-local calls before resolution. Auxiliary declarations
are available to every entry point but do not produce separate endpoints. -/
def Document.expandCalls (document : Document) : Except Diagnostic (List Protocol) := do
  checkDocument document
  for p in document.protocols do
    checkDistinct p.roles "role"
  let entries := document.protocols.filter (!·.isAux)
  entries.mapM (Calls.expand document.protocols)

/-- Lower to named global types for inspection. -/
def lower (document : Document) : Except Diagnostic (List LoweredProtocol) := do
  (← document.expandCalls).mapM lowerProtocol

end Mpst.Scribble
