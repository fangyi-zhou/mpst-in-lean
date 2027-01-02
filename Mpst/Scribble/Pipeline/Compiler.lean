import Mpst.Scribble.Syntax.Parser
import Mpst.Scribble.Lowering.Indexed
import Mpst.Scoped.Syntax.BinderLookup
import Mpst.Scoped.Projection.Plain
import Mpst.Scoped.Projection.Full
import Mpst.Theory.Cfsm.Compiler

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
        s!"protocol '{protocol}', role '{role}': undeclared role in global type"
    | .compilation protocol role reason =>
        let detail := match reason with
          | .unguardedVariable index => s!"unguarded recursion variable {index}"
          | .selfChannel => "communication with the same role"
          | .duplicateLabel => "duplicate label in a choice"
          | .invalidState => "invalid control state"
        s!"protocol '{protocol}', role '{role}': CFSM compilation failed ({detail})"

abbrev NamedLocal := Scoped.Local String String String 0

/-- Evaluate each role exactly once, preserving its index in the result type. -/
private def forRoles : {n : Nat} → {β : Fin n → Type} →
    ((i : Fin n) → Except PipelineError (β i)) → Except PipelineError ((i : Fin n) → β i)
  | 0, _, _ => pure (fun i => Fin.elim0 i)
  | _+1, _, f => do
    let first ← f 0
    let rest ← forRoles (fun i => f i.succ)
    return Scoped.casesDirect first rest

def ProjectionMode.apply (mode : ProjectionMode) {n : Nat} (owner : Fin n)
    (g : GlobalOf (Fin n) 0) : Option (Scoped.Local (Fin n) String String 0) :=
  match mode with
  | .plain => Scoped.Global.project owner g
  | .full => Scoped.Global.projectFull owner g

abbrev IndexedProtocol.roles (p : IndexedProtocol) := p.table.names

structure ProjectedProtocol extends IndexedProtocol where
  private mk ::
  mode : ProjectionMode
  locals : Vector (Scoped.Local table.Role String String 0) table.names.size
  projected : ∀ i : table.Role, mode.apply i type = some locals[i]
  deriving Repr

mutual
  private def namedLocal (t : RoleTable) : {d : Nat} → Scoped.Local t.Role String String d →
      Scoped.Local String String String d
    | _, .end => .end
    | _, .var i => .var i
    | _, .mu body => .mu (namedLocal t body)
    | _, .branch (dir, peer) l ps k rest =>
      .branch (dir, t.name peer) l ps (namedLocal t k) (namedBranches t rest)

  private def namedBranches (t : RoleTable) : {d : Nat} →
      Scoped.Branches (Direction × t.Role) String String d →
      Scoped.Branches (Direction × String) String String d
    | _, .nil => .nil
    | _, .cons l ps k rest => .cons l ps (namedLocal t k) (namedBranches t rest)
end

def ProjectedProtocol.endpoints (p : ProjectedProtocol) : List (String × NamedLocal) :=
  List.ofFn (n := p.roles.size) fun i => (p.roles[i], namedLocal p.table p.locals[i])

def ProjectedProtocol.endpoint? (p : ProjectedProtocol) (role : String) : Option NamedLocal :=
  (p.roles.finIdxOf? role).map fun i => namedLocal p.table p.locals[i]

mutual
  private theorem namedLocal_roundtrip (t : RoleTable) :
      ∀ {d : Nat} (l : Scoped.Local t.Role String String d),
        (namedLocal t l).mapRole t.names.finIdxOf? = some l
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => by simp [namedLocal, Scoped.Local.mapRole, namedLocal_roundtrip t body]
    | _, .branch (dir, peer) l ps k rest => by
      simp only [namedLocal, Scoped.Local.mapRole, RoleTable.name, t.lookup peer,
        namedLocal_roundtrip t k, namedBranches_roundtrip t rest]
      rfl

  private theorem namedBranches_roundtrip (t : RoleTable) :
      ∀ {d : Nat} (xs : Scoped.Branches (Direction × t.Role) String String d),
        Scoped.Local.mapRoleBranches t.names.finIdxOf? (namedBranches t xs) = some xs
    | _, .nil => rfl
    | _, .cons l ps k rest => by
      simp [namedBranches, Scoped.Local.mapRoleBranches,
        namedLocal_roundtrip t k, namedBranches_roundtrip t rest]
end

/-- Re-indexing a named API result recovers the exact projected local type. -/
theorem ProjectedProtocol.endpoint_roundtrip (p : ProjectedProtocol) (i : p.table.Role) :
    (p.endpoint? (p.table.name i)).bind (Scoped.Local.mapRole p.roles.finIdxOf?) =
      some p.locals[i] := by
  unfold endpoint? IndexedProtocol.roles RoleTable.name
  rw [p.table.lookup]
  exact namedLocal_roundtrip p.table _

private def projectChecked (g : IndexedProtocol) (mode : ProjectionMode) :
    Except PipelineError {p : ProjectedProtocol // p.toIndexedProtocol = g ∧ p.mode = mode} := do
  let get (i : g.table.Role) : Except PipelineError
      {l // mode.apply i g.type = some l} :=
    match mode.apply i g.type with
    | none => .error (.projection g.name (g.table.name i) mode)
    | some l => .ok ⟨l, rfl⟩
  let all ← forRoles get
  return ⟨⟨g, mode, Vector.ofFn (fun i => (all i).val), by
    intro i
    simpa using (all i).property⟩, rfl, rfl⟩

def IndexedProtocol.project (g : IndexedProtocol) (mode : ProjectionMode := .full) :
    Except PipelineError ProjectedProtocol :=
  (projectChecked g mode).map Subtype.val

/- Compatibility for callers that already hold a named global type.
Source compilation instead numbers the resolved program before normalisation. -/
mutual
  private def indexGlobal (t : RoleTable) (protocol : String) :
      {d : Nat} → ScopedGlobalType d → Except PipelineError (GlobalOf t.Role d)
    | _, .end => pure .end
    | _, .var i => pure (.var i)
    | _, .mu body => .mu <$> indexGlobal t protocol body
    | _, .branch channel l ps k rest => do
      let a : Action := ⟨channel.sender, channel.receiver, channel.distinct, l, ps⟩
      let some i := t.indexAction a
        | throw (.undeclaredPeer protocol
            (if (t.index channel.sender).isNone then channel.sender else channel.receiver))
      return .branch (Scoped.Global.channel i.val) l ps (← indexGlobal t protocol k)
        (← indexBranches t protocol rest)

  private def indexBranches (t : RoleTable) (protocol : String) :
      {d : Nat} → Surface.Menu String d → Except PipelineError (Surface.Menu t.Role d)
    | _, .nil => pure .nil
    | _, .cons l ps k rest => do
      return .cons l ps (← indexGlobal t protocol k) (← indexBranches t protocol rest)
end

def LoweredProtocol.project (p : LoweredProtocol) (mode : ProjectionMode := .full) :
    Except PipelineError ProjectedProtocol := do
  let some ⟨t, _⟩ := RoleTable.ofArray p.roles.toArray | throw (.duplicateRoles p.name)
  let g ← indexGlobal t p.name p.type
  IndexedProtocol.project ⟨p.name, t, g⟩ mode

/-- A machine with its original bounded states and ownership proof. Role indices
refer to the protocol's declaration order. -/
structure CompiledEndpoint (roles : Array String) where
  owner : Fin roles.size
  machine : Cfsm.Machine roles.size (Cfsm.Message String String) owner

structure CompiledProtocol extends ProjectedProtocol where
  private mk ::
  network : Cfsm.Network table.names.size (Cfsm.Message String String)
  compiled : ∀ i : table.Role, Cfsm.compileLocal i locals[i] = .ok (network i)

def CompiledProtocol.machines (p : CompiledProtocol) : List (CompiledEndpoint p.roles) :=
  List.ofFn fun i => ⟨i, p.network i⟩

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

def CompiledProtocol.machine? (p : CompiledProtocol) (role : String) :
    Option (CompiledEndpoint p.roles) :=
  (p.roles.finIdxOf? role).map fun i => ⟨i, p.network i⟩

theorem CompiledProtocol.machine_lookup (p : CompiledProtocol) (i : p.table.Role) :
    p.machine? (p.table.name i) = some ⟨i, p.network i⟩ := by
  unfold machine? IndexedProtocol.roles RoleTable.name
  rw [p.table.lookup]
  rfl

private def compileChecked (p : ProjectedProtocol) :
    Except PipelineError {c : CompiledProtocol // c.toProjectedProtocol = p} := do
  let get (i : p.table.Role) : Except PipelineError
      {m // Cfsm.compileLocal i p.locals[i] = .ok m} :=
    match Cfsm.compileLocal i p.locals[i] with
    | .error err => .error (.compilation p.name (p.table.name i) err)
    | .ok m => .ok ⟨m, rfl⟩
  let all ← forRoles get
  return ⟨⟨p, fun i => (all i).val, fun i => (all i).property⟩, rfl⟩

def ProjectedProtocol.compile (p : ProjectedProtocol) : Except PipelineError CompiledProtocol :=
  (compileChecked p).map Subtype.val

def Protocol.project (p : Protocol) (mode : ProjectionMode := .full) :
    Except PipelineError {out : ProjectedProtocol // out.toIndexedProtocol.From p ∧ out.mode = mode} := do
  let g ← (indexProtocol p).mapError .lower
  let out ← projectChecked g.val mode
  return ⟨out.val, by rw [out.property.1]; exact g.property, out.property.2⟩

def Protocol.compile (p : Protocol) (mode : ProjectionMode := .full) :
    Except PipelineError {out : CompiledProtocol // out.toIndexedProtocol.From p ∧ out.mode = mode} := do
  let projected ← p.project mode
  let out ← compileChecked projected.val
  return ⟨out.val, by
    change out.val.toProjectedProtocol.toIndexedProtocol.From p ∧ out.val.toProjectedProtocol.mode = mode
    rw [out.property]
    exact projected.property⟩

private def processSource {α : Type} (source : String) (process : Protocol → Except PipelineError α) :
    Except PipelineError (List α) := do
  let document ← (parse source).mapError .parse
  let entries ← document.expandCalls.mapError .lower
  entries.mapM process

def projectSource (source : String) (mode : ProjectionMode := .full) :
    Except PipelineError (List ProjectedProtocol) :=
  processSource source fun p => (p.project mode).map Subtype.val

def compileSource (source : String) (mode : ProjectionMode := .full) :
    Except PipelineError (List CompiledProtocol) :=
  processSource source fun p => (p.compile mode).map Subtype.val

end Mpst.Scribble
