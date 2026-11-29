import Mpst.Scribble.Parser
import Mpst.Scribble.Lower
import Mpst.Scoped.Projection
import Mpst.Scoped.FullProjection
import Mpst.Theory.CompileCfsm

namespace Mpst.Scribble

inductive ProjectionMode where
  | plain
  | full
  deriving DecidableEq, Repr

instance : ToString ProjectionMode where
  toString
    | .plain => "plain"
    | .full => "full"

inductive PipelineError where
  | parse (diagnostic : Diagnostic)
  | lower (diagnostic : Diagnostic)
  | duplicateRoles (protocol : String)
  | projection (protocol role : String) (mode : ProjectionMode)
  | undeclaredPeer (protocol role : String)
  | compilation (protocol role : String) (reason : Cfsm.CompileError)
  deriving Repr

instance : ToString PipelineError where
  toString
    | .parse diagnostic | .lower diagnostic => toString diagnostic
    | .duplicateRoles protocol => s!"protocol '{protocol}' has duplicate roles"
    | .projection protocol role mode =>
        s!"protocol '{protocol}', role '{role}': {mode} projection failed"
    | .undeclaredPeer protocol role =>
        s!"protocol '{protocol}', role '{role}': projected type refers to an undeclared role"
    | .compilation protocol role reason =>
        let detail := match reason with
          | .unguardedVariable index => s!"unguarded recursion variable {index}"
          | .selfChannel => "communication with the same role"
          | .duplicateLabel => "duplicate label in a choice"
          | .invalidState => "invalid control state"
        s!"protocol '{protocol}', role '{role}': CFSM compilation failed ({detail})"

abbrev NamedLocal := Scoped.Local String String String 0

/-- Endpoints are indexed in declaration order. The local types retain named peers
and intrinsically scoped recursion. -/
structure ProjectedProtocol where
  private mk ::
  name : String
  roles : Array String
  locals : Vector NamedLocal roles.size
  deriving Repr

def ProjectedProtocol.endpoints (protocol : ProjectedProtocol) : List (String × NamedLocal) :=
  List.ofFn (n := protocol.roles.size) fun role => (protocol.roles[role], protocol.locals[role])

def ProjectedProtocol.endpoint? (protocol : ProjectedProtocol) (role : String) : Option NamedLocal :=
  (protocol.roles.finIdxOf? role).map fun index => protocol.locals[index]

/-- Project every declared role, including unused roles, with full merge by default. -/
def LoweredProtocol.project (protocol : LoweredProtocol) (mode : ProjectionMode := .full) :
    Except PipelineError ProjectedProtocol := do
  unless protocol.roles.Nodup do
    throw (.duplicateRoles protocol.name)
  let roles := protocol.roles.toArray
  let locals ← Vector.ofFnM fun role => do
    let name := roles[role]
    let endpoint := match mode with
      | .plain => Scoped.Global.project name protocol.type
      | .full => Scoped.Global.projectFull name protocol.type
    let some endpoint := endpoint | throw (.projection protocol.name name mode)
    return endpoint
  return ⟨protocol.name, roles, locals⟩

/-- A machine with its original bounded states and ownership proof. Role indices
refer to the protocol's declaration order. -/
structure CompiledEndpoint (roles : Array String) where
  owner : Fin roles.size
  machine : Cfsm.Machine roles.size (Cfsm.Message String String) owner

structure CompiledProtocol where
  private mk ::
  name : String
  roles : Array String
  machines : List (CompiledEndpoint roles)

structure NamedTransition where
  source : Nat
  target : Nat
  direction : Direction
  peer : String
  label : String
  payloads : List String
  deriving Repr, DecidableEq

def CompiledEndpoint.role {roles : Array String} (endpoint : CompiledEndpoint roles) : String :=
  roles[endpoint.owner]

/-- A named view of the checked edges. Transition directions are relative to
the owner of the machine. -/
def CompiledEndpoint.transitions {roles : Array String} (endpoint : CompiledEndpoint roles) :
    List NamedTransition :=
  endpoint.machine.edges.map fun (source, event, target) =>
    ⟨source.val, target.val, event.direction, roles[Scoped.Async.peer event],
      event.message.1, event.message.2⟩

def CompiledProtocol.machine? (protocol : CompiledProtocol) (role : String) :
    Option (CompiledEndpoint protocol.roles) :=
  protocol.machines.find? (·.role == role)

/-- Compile the projected types using a shared role numbering for all machines. -/
def ProjectedProtocol.compile (protocol : ProjectedProtocol) : Except PipelineError CompiledProtocol := do
  let machines ← List.ofFnM fun owner => do
    let role := protocol.roles[owner]
    let some indexed := protocol.locals[owner].mapRole protocol.roles.finIdxOf?
      | throw (.undeclaredPeer protocol.name role)
    let machine ← (Cfsm.compileLocal owner indexed).mapError (.compilation protocol.name role)
    return ⟨owner, machine⟩
  return ⟨protocol.name, protocol.roles, machines⟩

/-- Parse and lower an entire document, then project its protocols in source order. -/
def projectSource (source : String) (mode : ProjectionMode := .full) :
    Except PipelineError (List ProjectedProtocol) := do
  let document ← (parse source).mapError .parse
  let protocols ← (lower document).mapError .lower
  protocols.mapM (·.project mode)

/-- Compile every protocol in a Scribble document. -/
def compileSource (source : String) (mode : ProjectionMode := .full) :
    Except PipelineError (List CompiledProtocol) := do
  (← projectSource source mode).mapM ProjectedProtocol.compile

end Mpst.Scribble
