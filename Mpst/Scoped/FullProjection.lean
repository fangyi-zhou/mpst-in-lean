import Mpst.Scoped.HeadFrontier
import Mpst.Scoped.RegularMerge
import Mpst.Scoped.ReifyGraph

namespace Mpst.Scoped.Control.Graph

variable {Role Label SortName : Type}
open Mpst.Scoped.Local (Alternative Head mergeHeads)

private def singleton {width : Nat} (state : Fin width) : BitVec width :=
  BitVec.twoPow width state.val

private def combine [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] (width : Nat) (frontier : Fin width → Option (List (Head Role Label SortName (Fin width))))
    (key : BitVec width) : Option (Head Role Label SortName (BitVec width)) := do
  let members := (List.finRange width).filter key.getLsb
  let menus ← members.mapM frontier
  let first :: rest := menus.flatten | none
  rest.foldlM (fun head next => mergeHeads (· ||| ·) head (next.map singleton)) (first.map singleton)

private abbrev Rows (Role Label SortName : Type) (width : Nat) :=
  List (BitVec width × Head Role Label SortName (BitVec width))

private theorem visitedBound {seen : Rows Role Label SortName width} (distinct : (seen.map Prod.fst).Nodup) :
    seen.length ≤ 2 ^ width := by
  have subset : seen.map Prod.fst ⊆ (List.finRange (2 ^ width)).map BitVec.ofFin := by
    intro key _
    exact List.mem_map.mpr ⟨key.toFin, List.mem_finRange _, rfl⟩
  simpa only [List.length_map, List.length_finRange] using distinct.length_le_of_subset subset

/-- Explore only reachable subsets. Processing a new subset adds it to the
visited rows. A repeated subset only removes an entry from the worklist. -/
private def visit {width : Nat} (unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width)))
    (pending : List (BitVec width)) (visited : Rows Role Label SortName width)
    (distinct : (visited.map Prod.fst).Nodup) : Option (Rows Role Label SortName width) :=
  match pending with
  | [] => some visited
  | key :: rest =>
    if seen : key ∈ visited.map Prod.fst then
      visit unfoldHead rest visited distinct
    else do
      let head ← unfoldHead key
      let targets := head.alternatives.map Alternative.next
      visit unfoldHead (targets ++ rest) ((key, head) :: visited) (List.nodup_cons.mpr ⟨seen, distinct⟩)
termination_by (2 ^ width - visited.length, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ ?_
    have bound := visitedBound (seen := (key, head) :: visited) (List.nodup_cons.mpr ⟨seen, distinct⟩)
    simp only [List.length_cons] at bound ⊢
    omega

private def targetIndex (keys : List (BitVec width)) (target : BitVec width) : Option (Fin keys.length) :=
  match found : keys.findIdx? (· == target) with
  | none => none
  | some index => some ⟨index, (List.findIdx?_eq_some_iff_getElem.mp found).choose⟩

private def closeHead {A B : Type} (locate : A → Option B) :
    Head Role Label SortName A → Option (Head Role Label SortName B)
  | .end => some .end
  | .choice dir peer first rest => do
    let convert (alt : Alternative Label SortName A) : Option (Alternative Label SortName B) := do
      let target ← locate alt.next
      return ⟨alt.label, alt.sorts, target⟩
    return .choice dir peer (← convert first) (← rest.mapM convert)

/-- Store only the reachable subset states and use bounded indices for all edges. -/
private def closeRows (rows : Rows Role Label SortName width) (root : BitVec width) :
    Option (Local.Graph Role Label SortName) :=
  let keys := rows.map Prod.fst
  let locate := targetIndex keys
  match locate root, rows.mapM (fun row => closeHead locate row.2) with
  | some start, some heads =>
    let table := heads.toArray
    if same : table.size = keys.length then
      some {
        State := Fin keys.length
        states := List.finRange keys.length
        allStates := List.mem_finRange
        stateEq := inferInstance
        start
        head := fun index => table[index.val]'(by rw [same]; exact index.isLt)
      }
    else none
  | _, _ => none

/-- Project a role with full receive merging and exact send menus. A subset
represents the global alternatives whose local continuations must be merged. -/
def projectFull [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) : Option (Local.Graph Role Label SortName) :=
  let root := singleton graph.start
  match visit (combine graph.size (graph.frontiers role)) [root] [] List.nodup_nil with
  | none => none
  | some rows => closeRows rows root

end Mpst.Scoped.Control.Graph

namespace Mpst.Scoped.Global

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

/-- Full-merge projection of a closed scoped protocol. -/
def projectFull (role : Role) (protocol : Scoped.Global Role Label SortName 0) :
    Option (Scoped.Local Role Label SortName 0) :=
  match Control.compile protocol with
  | .error _ => none
  | .ok graph =>
    match graph.projectFull role with
    | none => none
    | some endpoint => some (endpoint.reify endpoint.start)

theorem projectFull_guarded {role : Role} {protocol : Scoped.Global Role Label SortName 0}
    {type : Scoped.Local Role Label SortName 0} (success : projectFull role protocol = some type) :
    type.guarded := by
  unfold projectFull at success
  split at success
  · cases success
  · split at success
    · cases success
    · rename_i endpoint _
      have same := Option.some.inj success
      exact same ▸ endpoint.reify_guarded endpoint.start

end Mpst.Scoped.Global
