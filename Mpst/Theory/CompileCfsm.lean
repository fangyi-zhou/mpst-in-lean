import Mpst.Theory.AsyncCfsm

namespace Mpst.Cfsm

variable {n : Nat} {Label SortName : Type}

abbrev Message (Label SortName : Type) := Label × List SortName

inductive CompileError where
  | unboundVariable (index : Nat)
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

variable [DecidableEq Label]

mutual
  /-- Pending binders share the next visible control state. A variable can only
  target a state already assigned to a binder. -/
  private def compileNode (owner : Fin n) (bound : List Nat) (pending : Nat) :
      Local (Fin n) Label SortName → Compiler Label SortName owner Nat
    | .end => fresh
    | .mu body => compileNode owner bound (pending + 1) body
    | .var index =>
      if index < pending then throw (.unguardedVariable index)
      else
        match bound[index - pending]? with
        | none => throw (.unboundVariable index)
        | some target => pure target
    | .branch direction peer first rest =>
      if distinct : owner ≠ peer then do
        if ¬ ((first :: rest).map Prod.fst).Nodup then
          throw .duplicateLabel
        let state ← fresh
        let scope := List.replicate pending state ++ bound
        compileEdge owner scope state peer direction distinct first
        compileEdges owner scope state peer direction distinct rest
        return state
      else throw .selfChannel


  private def compileEdge (owner : Fin n) (bound : List Nat) (source : Nat) (peer : Fin n)
      (direction : Direction) (distinct : owner ≠ peer) :
      Local.Alternative (Fin n) Label SortName → Compiler Label SortName owner Unit
    | (label, sorts, next) => do
      let target ← compileNode owner bound 0 next
      let event := makeEvent owner peer direction distinct (label, sorts)
      modify fun state => { state with edges := ⟨source, event.val, target, event.property⟩ :: state.edges }

  private def compileEdges (owner : Fin n) (bound : List Nat) (source : Nat) (peer : Fin n)
      (direction : Direction) (distinct : owner ≠ peer) :
      List (Local.Alternative (Fin n) Label SortName) → Compiler Label SortName owner Unit
    | [] => pure ()
    | first :: rest => do
      compileEdge owner bound source peer direction distinct first
      compileEdges owner bound source peer direction distinct rest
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
def compileLocal (owner : Fin n) (type : Local (Fin n) Label SortName) :
    Except CompileError (Machine n (Message Label SortName) owner) := do
  let (start, built) ← (compileNode owner [] 0 type).run {}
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
