import Mpst.Scoped.RegularLocal

namespace Mpst.Scoped.Control

open Mpst.Scoped.Local (Alternative)

variable {Guard Label SortName : Type}

/-- One visible node of a scoped type with the recursion removed. -/
inductive Node (Guard Label SortName State : Type) where
  | end
  | branch (guard : Guard) (first : Alternative Label SortName State)
      (rest : List (Alternative Label SortName State))
      (distinct : ((first :: rest).map Alternative.label).Nodup)

structure Graph (Guard Label SortName : Type) where
  size : Nat
  start : Fin size
  head : Fin size → Node Guard Label SortName (Fin size)

inductive CompileError where
  | unguardedVariable (index : Nat)
  | duplicateLabel
  deriving Repr, DecidableEq

mutual
  private def count : {depth : Nat} → Term Guard Label SortName depth → Nat
    | _, .end => 1
    | _, .var _ => 0
    | _, .mu body => count body
    | _, .branch _ _ _ first rest => 1 + count first + countRest rest

  private def countRest : {depth : Nat} → Branches Guard Label SortName depth → Nat
    | _, .nil => 0
    | _, .cons _ _ next rest => count next + countRest rest
end

private abbrev Scope (depth size : Nat) := Fin depth → Option (Fin size)

private structure CompiledBranches (Guard Label SortName : Type) (size slots : Nat) (labels : List Label) where
  offered : List (Alternative Label SortName (Fin size))
  nodes : Vector (Node Guard Label SortName (Fin size)) slots
  preservedLabels : offered.map Alternative.label = labels

section Compilation

variable [DecidableEq Label]

mutual
  /-- Allocate a contiguous block in preorder. An unassigned binder is
  attached to the first branch beneath it. A variable uses its lexical target. -/
  private def compileFrom {size depth : Nat} (scope : Scope depth size)
      (offset : Nat) (term : Term Guard Label SortName depth) (fits : offset + count term ≤ size) :
      Except CompileError (Fin size × Vector (Node Guard Label SortName (Fin size)) (count term)) :=
    match term with
    | .end =>
      .ok (⟨offset, by simp only [count] at fits; omega⟩, Vector.singleton .end)
    | .mu body => compileFrom (Fin.cases none scope) offset body fits
    | .var index =>
      match scope index with
      | some target => .ok (target, #v[])
      | none => .error (.unguardedVariable index.val)
    | .branch guard label sorts first rest =>
      if valid : (label :: rest.labels).Nodup then do
        have space : offset + 1 + count first + countRest rest ≤ size := by
          simpa only [count, ← Nat.add_assoc] using fits
        let source : Fin size := ⟨offset, by omega⟩
        let guarded := fun i => (scope i).or (some source)
        let (target, child) ← compileFrom guarded (offset + 1) first (by omega)
        let tail ← compileRest guarded (offset + 1 + count first) rest space
        let menu : ((⟨label, sorts, target⟩ :: tail.offered).map Alternative.label).Nodup := by
          simpa only [List.map_cons, Alternative.label, tail.preservedLabels] using valid
        let row := Node.branch guard ⟨label, sorts, target⟩ tail.offered menu
        return (source, Vector.singleton row ++ child ++ tail.nodes)
      else .error .duplicateLabel

  private def compileRest {size depth : Nat} (scope : Scope depth size)
      (offset : Nat) (rest : Branches Guard Label SortName depth) (fits : offset + countRest rest ≤ size) :
      Except CompileError (CompiledBranches Guard Label SortName size (countRest rest) rest.labels) :=
    match rest with
    | .nil => .ok ⟨[], #v[], rfl⟩
    | .cons label sorts next rest => do
      have space : offset + count next + countRest rest ≤ size := by
        simpa only [countRest, ← Nat.add_assoc] using fits
      let (target, child) ← compileFrom scope offset next (by omega)
      let tail ← compileRest scope (offset + count next) rest space
      return ⟨⟨label, sorts, target⟩ :: tail.offered, child ++ tail.nodes,
        congrArg (label :: ·) tail.preservedLabels⟩
end

/-- Turn closed guarded syntax into a finite graph of visible heads. The
graph's edges are well-scoped by construction and have distinct labels. -/
def compile (term : Term Guard Label SortName 0) : Except CompileError (Graph Guard Label SortName) := do
  let (start, nodes) ← compileFrom Fin.elim0 0 term (by simp)
  return ⟨count term, start, nodes.get⟩

end Compilation

variable {Role : Type}

/-- Use the same compiled control graph as a directed local graph. -/
def Graph.toLocal (graph : Graph (Direction × Role) Label SortName) : Local.Graph Role Label SortName where
  State := Fin graph.size
  states := List.finRange graph.size
  allStates := List.mem_finRange
  stateEq := inferInstance
  start := graph.start
  head state :=
    match graph.head state with
    | .end => .end
    | .branch (direction, peer) first rest _ => .choice direction peer first rest

theorem Graph.toLocal_wellFormed (graph : Graph (Direction × Role) Label SortName) : graph.toLocal.WellFormed := by
  intro state
  unfold Graph.toLocal
  change (Local.Head.alternatives (match graph.head state with
    | .end => .end
    | .branch (direction, peer) first rest _ => .choice direction peer first rest) |>.map Alternative.label).Nodup
  cases graph.head state with
  | «end» => exact List.nodup_nil
  | branch action first rest unique => exact unique

end Mpst.Scoped.Control
