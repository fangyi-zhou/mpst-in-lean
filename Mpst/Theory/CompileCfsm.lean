import Mpst.Theory.AsyncCfsm
import Mpst.Scoped.Local

namespace Mpst.Cfsm

variable {n : Nat} {Label SortName : Type}

abbrev Message (Label SortName : Type) := Label × List SortName

inductive CompileError where
  | unguardedVariable (index : Nat)
  | selfChannel
  | duplicateLabel
  | invalidState
  deriving Repr, DecidableEq

private structure NumberedEdge (n : Nat) (Label SortName : Type) (owner : Fin n) where
  source : Nat
  event : Event n (Message Label SortName)
  target : Nat
  owned : event.subject = owner

private structure Builder (n : Nat) (Label SortName : Type) (owner : Fin n) where
  size : Nat := 0
  edges : List (NumberedEdge n Label SortName owner) := []

private abbrev Compiler (Label SortName : Type) (owner : Fin n) :=
  StateT (Builder n Label SortName owner) (Except CompileError)

private def fresh {owner : Fin n} : Compiler Label SortName owner Nat := do
  let size := (← get).size
  modify fun state => { state with size := size + 1 }
  return size

private def makeChannel (owner peer : Fin n) (dir : Direction) (distinct : owner ≠ peer) : Channel n :=
  match dir with
  | .send => ⟨owner, peer, distinct⟩
  | .receive => ⟨peer, owner, Ne.symm distinct⟩

private def makeEvent (owner peer : Fin n) (dir : Direction) (distinct : owner ≠ peer)
    (message : Message Label SortName) :
    { event : Event n (Message Label SortName) // event.subject = owner } :=
  ⟨⟨dir, makeChannel owner peer dir distinct, message⟩, by cases dir <;> rfl⟩

private abbrev Scope (depth : Nat) := Fin depth → Option Nat

private def addEdge {owner : Fin n} (source target : Nat)
    (event : { event : Event n (Message Label SortName) // event.subject = owner }) :
    Compiler Label SortName owner Unit :=
  modify fun state => { state with edges := ⟨source, event.val, target, event.property⟩ :: state.edges }

private def labels : {depth : Nat} →
    Scoped.Branches (Direction × Fin n) Label SortName depth → List Label
  | _, .nil => []
  | _, .cons label _ _ rest => label :: labels rest

variable [DecidableEq Label]

mutual
  /-- A binder is assigned a control state by the next visible action. In-scope
  variables without an assigned state are unguarded. -/
  private def compileNode (owner : Fin n) : {depth : Nat} → Scope depth →
      Scoped.Local (Fin n) Label SortName depth → Compiler Label SortName owner Nat
    | _, _, .end => fresh
    | _, scope, .mu body => compileNode owner (Fin.cases none scope) body
    | _, scope, .var index =>
      match scope index with
      | none => throw (.unguardedVariable index.val)
      | some target => pure target
    | _, scope, .branch (direction, peer) label sorts next rest =>
      if distinct : owner ≠ peer then do
        if ¬ (label :: labels rest).Nodup then
          throw .duplicateLabel
        let source ← fresh
        let guarded := fun index => (scope index).or (some source)
        let target ← compileNode owner guarded next
        addEdge source target (makeEvent owner peer direction distinct (label, sorts))
        compileEdges owner guarded source peer direction distinct rest
        return source
      else throw .selfChannel

  private def compileEdges (owner : Fin n) : {depth : Nat} → Scope depth →
      (source : Nat) → (peer : Fin n) → (direction : Direction) → (distinct : owner ≠ peer) →
      Scoped.Branches (Direction × Fin n) Label SortName depth → Compiler Label SortName owner Unit
    | _, _, _, _, _, _, .nil => pure ()
    | _, scope, source, peer, direction, distinct, .cons label sorts next rest => do
      let target ← compileNode owner scope next
      addEdge source target (makeEvent owner peer direction distinct (label, sorts))
      compileEdges owner scope source peer direction distinct rest
end

private def NumberedEdge.checked {owner : Fin n} (size : Nat)
    (edge : NumberedEdge n Label SortName owner) :
    Except CompileError { triplet : Fin size × Event n (Message Label SortName) × Fin size //
      triplet.2.1.subject = owner } :=
  if sources : edge.source < size then
    if targets : edge.target < size then
      .ok ⟨(⟨edge.source, sources⟩, edge.event, ⟨edge.target, targets⟩), edge.owned⟩
    else .error .invalidState
  else .error .invalidState

/-- Convert a closed, guarded local type to a finite machine. Recursion
variables become back edges and introduce no silent actions. -/
def compileLocal (owner : Fin n) (type : Scoped.Local (Fin n) Label SortName 0) :
    Except CompileError (Machine n (Message Label SortName) owner) := do
  let (start, built) ← (compileNode owner Fin.elim0 type).run {}
  if h : start < built.size then
    let edges ← built.edges.reverse.mapM (NumberedEdge.checked built.size)
    return {
      size := built.size
      start := ⟨start, h⟩
      edges := edges.map Subtype.val
      owned := by
        intro result member
        obtain ⟨edge, _, rfl⟩ := List.mem_map.mp member
        exact edge.property
    }
  else
    throw .invalidState

end Mpst.Cfsm
