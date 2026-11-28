import Mpst.Scoped.HeadFrontier
import Mpst.Scoped.RegularMerge
import Mpst.Scoped.ReifyGraph

namespace Mpst.Scoped.Control.Graph

variable {Role Label SortName : Type}
open Mpst.Scoped.Local (Alternative Head mergeHeads)

private def singleton {width : Nat} (state : Fin width) : BitVec width :=
  BitVec.twoPow width state.val

private def combine [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {width : Nat} (frontier : Fin width → Option (List (Head Role Label SortName (Fin width))))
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

private abbrev InWorklist (pending : List (BitVec width)) (visited : Rows Role Label SortName width)
    (key : BitVec width) : Prop :=
  key ∈ visited.map Prod.fst ∨ key ∈ pending

private structure ClosedRows {width : Nat}
    (unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width))) (root : BitVec width) where
  rows : Rows Role Label SortName width
  containsRoot : root ∈ rows.map Prod.fst
  realizes : ∀ row ∈ rows, unfoldHead row.1 = some row.2
  closed : ∀ row ∈ rows, ∀ alt ∈ row.2.alternatives, alt.next ∈ rows.map Prod.fst

/-- Explore only reachable subsets. Processing a new subset adds it to the
visited rows. A repeated subset only removes an entry from the worklist. -/
private def visit {width : Nat} (unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width)))
    (root : BitVec width) (pending : List (BitVec width)) (visited : Rows Role Label SortName width)
    (distinct : (visited.map Prod.fst).Nodup)
    (realizes : ∀ row ∈ visited, unfoldHead row.1 = some row.2)
    (containsRoot : InWorklist pending visited root)
    (edges : ∀ row ∈ visited, ∀ alt ∈ row.2.alternatives, InWorklist pending visited alt.next) :
    Option (ClosedRows unfoldHead root) :=
  match pending with
  | [] => some ⟨visited, containsRoot.resolve_right List.not_mem_nil,
      realizes, fun row found alt present => (edges row found alt present).resolve_right List.not_mem_nil⟩
  | key :: rest =>
    if seen : key ∈ visited.map Prod.fst then
      let keep {s} (present : InWorklist (key :: rest) visited s) : InWorklist rest visited s := by
        rcases present with present | pending
        · exact .inl present
        · rcases List.mem_cons.mp pending with rfl | rest
          · exact .inl seen
          · exact .inr rest
      visit unfoldHead root rest visited distinct realizes (keep containsRoot)
        (fun row found alt present => keep (edges row found alt present))
    else
      match computed : unfoldHead key with
      | none => none
      | some head =>
        let targets := head.alternatives.map Alternative.next
        let extended := (key, head) :: visited
        let keep {s} (present : InWorklist (key :: rest) visited s) :
            InWorklist (targets ++ rest) extended s := by
          rcases present with present | pending
          · exact .inl (List.mem_cons_of_mem _ present)
          · rcases List.mem_cons.mp pending with rfl | rest
            · exact .inl List.mem_cons_self
            · exact .inr (List.mem_append_right _ rest)
        visit unfoldHead root (targets ++ rest) extended (List.nodup_cons.mpr ⟨seen, distinct⟩)
          (fun row member => by
            rcases List.mem_cons.mp member with rfl | found
            · exact computed
            · exact realizes row found)
          (keep containsRoot)
          (fun row member alt present => by
            rcases List.mem_cons.mp member with rfl | found
            · exact .inr (List.mem_append_left _ (List.mem_map_of_mem present))
            · exact keep (edges row found alt present))
termination_by (2 ^ width - visited.length, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ ?_
    have bound := visitedBound (seen := (key, head) :: visited) (List.nodup_cons.mpr ⟨seen, distinct⟩)
    simp only [List.length_cons] at bound ⊢
    omega

private theorem visit_of_closed {width : Nat}
    (unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width))) (root : BitVec width)
    (invariant : BitVec width → Prop)
    (progress : ∀ key, invariant key → ∃ head, unfoldHead key = some head ∧
      ∀ alt ∈ head.alternatives, invariant alt.next)
    (pending : List (BitVec width)) (visited : Rows Role Label SortName width)
    (distinct : (visited.map Prod.fst).Nodup)
    (realizes : ∀ row ∈ visited, unfoldHead row.1 = some row.2)
    (containsRoot : InWorklist pending visited root)
    (edges : ∀ row ∈ visited, ∀ alt ∈ row.2.alternatives, InWorklist pending visited alt.next)
    (valid : ∀ key ∈ pending, invariant key) :
    (visit unfoldHead root pending visited distinct realizes containsRoot edges).isSome := by
  induction pending, visited, distinct, realizes, containsRoot, edges using visit.induct unfoldHead root with
  | case1 => rw [visit]; rfl
  | case2 _ _ _ _ _ _ _ seen _ _ _ ih =>
    rw [visit, dite_eq_left seen]
    exact ih (fun key member => valid key (List.mem_cons_of_mem _ member))
  | case3 _ _ _ key _ _ _ _ missing _ _ =>
    obtain ⟨head, found, _⟩ := progress key (valid key List.mem_cons_self)
    rw [found] at missing
    cases missing
  | case4 _ _ _ key _ _ _ fresh head found _ _ _ _ _ ih =>
    obtain ⟨_, expected, children⟩ := progress key (valid key List.mem_cons_self)
    have same := Option.some.inj (expected.symm.trans found)
    subst head
    rw [visit, dite_eq_right fresh]
    split
    · rename_i missing
      rw [expected] at missing
      cases missing
    · rename_i observed sameView
      have same := Option.some.inj (expected.symm.trans sameView)
      subst observed
      exact ih (fun target member => by
        rcases List.mem_append.mp member with queued | older
        · obtain ⟨alt, offered, rfl⟩ := List.mem_map.mp queued
          exact children alt offered
        · exact valid target (List.mem_cons_of_mem _ older))

private def rowKey (rows : Rows Role Label SortName width) (state : Fin rows.length) : BitVec width :=
  (rows.get state).1

private def locate (rows : Rows Role Label SortName width) (key : BitVec width)
    (member : key ∈ rows.map Prod.fst) : Fin rows.length :=
  ⟨(rows.map Prod.fst).idxOf key, by simpa using List.idxOf_lt_length_iff.mpr member⟩

private theorem locate_key (rows : Rows Role Label SortName width) (key : BitVec width)
    (member : key ∈ rows.map Prod.fst) :
    rowKey rows (locate rows key member) = key := by
  unfold rowKey locate
  exact (List.getElem_map Prod.fst).symm.trans
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr member))

private def linkHead (rows : Rows Role Label SortName width) (head : Head Role Label SortName (BitVec width))
    (closed : ∀ alt ∈ head.alternatives, alt.next ∈ rows.map Prod.fst) :
    Head Role Label SortName (Fin rows.length) :=
  match head with
  | .end => .end
  | .choice dir peer first rest =>
    let firstLink : Alternative Label SortName (Fin rows.length) :=
      ⟨first.label, first.sorts, locate rows first.next (closed first List.mem_cons_self)⟩
    let tailLinks := rest.attach.map (fun alt =>
      (⟨alt.val.label, alt.val.sorts,
        locate rows alt.val.next (closed alt.val (List.mem_cons_of_mem _ alt.property))⟩ :
          Alternative Label SortName (Fin rows.length)))
    .choice dir peer firstLink tailLinks

private theorem linkHead_keys (rows : Rows Role Label SortName width)
    (head : Head Role Label SortName (BitVec width)) (closed : ∀ alt ∈ head.alternatives, alt.next ∈ rows.map Prod.fst) :
    (linkHead rows head closed).map (rowKey rows) = head := by
  cases head with
  | «end» => rfl
  | choice dir peer first rest =>
    simp only [linkHead, Head.map, List.map_map, Function.comp_def, Alternative.map, locate_key]
    simp

private def ClosedRows.heads {width : Nat}
    {unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width))}
    {root : BitVec width} (table : ClosedRows unfoldHead root) :
    Vector (Head Role Label SortName (Fin table.rows.length)) table.rows.length :=
  Vector.ofFn fun state => linkHead table.rows (table.rows.get state).2
    (table.closed _ (List.getElem_mem state.isLt))

private def ClosedRows.toGraph {width : Nat}
    {unfoldHead : BitVec width → Option (Head Role Label SortName (BitVec width))}
    {root : BitVec width} (table : ClosedRows unfoldHead root) : Local.Graph Role Label SortName :=
  let heads := table.heads
  { State := Fin table.rows.length
    states := List.finRange table.rows.length
    allStates := List.mem_finRange
    stateEq := inferInstance
    start := locate table.rows root table.containsRoot
    head := heads.get }

/-- The next projected head for a subset of global control states. A shared
label combines the successor subsets, and an unshared input keeps its target. -/
def fullHead [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) :
    BitVec graph.size → Option (Head Role Label SortName (BitVec graph.size)) :=
  combine (graph.frontiers role)

/-- Project a role with full receive merging and exact send menus. A subset
represents the global alternatives whose local continuations must be merged. -/
def projectFull [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) : Option (Local.Graph Role Label SortName) :=
  let root := singleton graph.start
  let explored := visit (graph.fullHead role) root [root] [] List.nodup_nil
    (by simp) (.inr List.mem_cons_self) (by simp)
  match explored with
  | none => none
  | some table => some table.toGraph

/-- Every linked edge uses the target subset computed for its menu. This holds
at the start and at every reachable state, including cycles. -/
theorem projectFull_respects_heads [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role} {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    ∃ encode : endpoint.State → BitVec graph.size,
      encode endpoint.start = BitVec.twoPow graph.size graph.start.val ∧
      ∀ state, graph.fullHead role (encode state) = some ((endpoint.head state).map encode) := by
  unfold projectFull at success
  dsimp only at success
  split at success
  · cases success
  · rename_i table _
    have same := Option.some.inj success
    subst endpoint
    refine ⟨rowKey table.rows, locate_key _ _ table.containsRoot, ?_⟩
    intro state
    change graph.fullHead role (rowKey table.rows state) =
      some (table.heads[state.val].map (rowKey table.rows))
    rw [ClosedRows.heads, Vector.getElem_ofFn, linkHead_keys]
    exact table.realizes _ (List.getElem_mem state.isLt)

/-- A set of subsets containing the initial one, with a defined head and
all target subsets inside the set, is enough for full projection to succeed. -/
theorem projectFull_of_head_closed [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role}
    (invariant : BitVec graph.size → Prop) (root : invariant (BitVec.twoPow graph.size graph.start.val))
    (progress : ∀ key, invariant key → ∃ head, graph.fullHead role key = some head ∧
      ∀ alt ∈ head.alternatives, invariant alt.next) :
    (graph.projectFull role).isSome := by
  unfold projectFull
  dsimp only
  have succeeds := visit_of_closed (graph.fullHead role) (singleton graph.start) invariant progress
    [singleton graph.start] [] List.nodup_nil (by simp) (.inr List.mem_cons_self) (by simp)
    (fun key member => (List.mem_singleton.mp member).symm ▸ root)
  split
  · rename_i missing
    rw [missing] at succeeds
    cases succeeds
  · rfl

theorem projectFull_head_closed_iff [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) :
    (graph.projectFull role).isSome ↔ ∃ invariant : BitVec graph.size → Prop,
      invariant (BitVec.twoPow graph.size graph.start.val) ∧
      ∀ key, invariant key → ∃ head, graph.fullHead role key = some head ∧
        ∀ alt ∈ head.alternatives, invariant alt.next := by
  constructor
  · intro succeeds
    obtain ⟨endpoint, found⟩ := Option.isSome_iff_exists.mp succeeds
    obtain ⟨encode, root, heads⟩ := projectFull_respects_heads found
    refine ⟨fun key => ∃ state, encode state = key, ⟨endpoint.start, root⟩, ?_⟩
    rintro key ⟨state, rfl⟩
    refine ⟨_, heads state, ?_⟩
    intro alt present
    rw [Head.alternatives_map] at present
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp present
    exact ⟨original.next, rfl⟩
  · rintro ⟨invariant, root, progress⟩
    exact projectFull_of_head_closed invariant root progress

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
