import Mpst.Scoped.Graph.HeadFrontier
import Mpst.Scoped.Merge.MergeFamily
import Mpst.Scoped.Graph.ReifyGraph

namespace Mpst.Scoped.Control.Graph

variable {Role Label SortName : Type}
open Mpst.Scoped.Local (Alternative Head mergeHeadFamily mergeHeadFamily_lower
  mergeHeadFamily_of_common mergeHeadFamily_keeps_successors)

private def singleton {width : Nat} (state : Fin width) : BitVec width :=
  BitVec.twoPow width state.val

theorem mem_singleton_subset {state target : Fin width} :
    (BitVec.twoPow width target.val).getLsb state = true ↔ target = state := by
  change (BitVec.twoPow width target.val).getLsbD state.val = true ↔ _
  simp only [BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun both => Fin.ext both.2, fun same => ⟨target.isLt, congrArg Fin.val same⟩⟩

private theorem mem_union {a b : BitVec width} {state : Fin width} :
    (a ||| b).getLsb state = true ↔ a.getLsb state = true ∨ b.getLsb state = true := by
  change (a ||| b).getLsbD state.val = true ↔ _
  rw [BitVec.getLsbD_or]
  exact Iff.of_eq (Bool.or_eq_true _ _)

private def subsetMembers (key : BitVec width) : List (Fin width) :=
  (List.finRange width).filter key.getLsb

private theorem mem_subsetMembers {key : BitVec width} {state : Fin width} :
    state ∈ subsetMembers key ↔ key.getLsb state = true := by
  simp [subsetMembers, List.mem_finRange]

private def collectMenus {State : Type} (frontier : State → Option (List (Head Role Label SortName State))) :
    List State → Option (List (Head Role Label SortName State))
  | [] => some []
  | state :: rest => do
    let visible ← frontier state
    let later ← collectMenus frontier rest
    return visible ++ later

private theorem collectMenus_of_total {State : Type} {frontier : State → Option (List (Head Role Label SortName State))}
    {states : List State} (total : ∀ state ∈ states, (frontier state).isSome) :
    (collectMenus frontier states).isSome := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
    obtain ⟨head, found⟩ := Option.isSome_iff_exists.mp (total state List.mem_cons_self)
    obtain ⟨tail, computed⟩ := Option.isSome_iff_exists.mp (ih (fun s member => total s (List.mem_cons_of_mem _ member)))
    simp [collectMenus, found, computed]

private theorem collectMenus_spec {State : Type} {frontier : State → Option (List (Head Role Label SortName State))}
    {states : List State} {menus : List (Head Role Label SortName State)}
    (found : collectMenus frontier states = some menus) :
    (∀ state ∈ states, (frontier state).isSome) ∧
    ∀ menu, menu ∈ menus ↔ ∃ state ∈ states, ∃ visible, frontier state = some visible ∧ menu ∈ visible := by
  induction states generalizing menus with
  | nil =>
    have same := Option.some.inj found
    subst menus
    simp
  | cons state rest ih =>
    rw [collectMenus] at found
    obtain ⟨first, exposed, after⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨later, computed, joined⟩ := Option.bind_eq_some_iff.mp after
    have same := Option.some.inj joined
    subst menus
    obtain ⟨total, origins⟩ := ih computed
    refine ⟨?_, fun menu => ⟨?_, ?_⟩⟩
    · intro other member
      rcases List.mem_cons.mp member with rfl | later
      · exact Option.isSome_iff_exists.mpr ⟨_, exposed⟩
      · exact total _ later
    · intro present
      rcases List.mem_append.mp present with inFirst | inLater
      · exact ⟨state, List.mem_cons_self, first, exposed, inFirst⟩
      · obtain ⟨other, member, visible, itsFrontier, found⟩ := (origins menu).mp inLater
        exact ⟨other, List.mem_cons_of_mem _ member, visible, itsFrontier, found⟩
    · rintro ⟨other, member, visible, itsFrontier, present⟩
      rcases List.mem_cons.mp member with rfl | inRest
      · obtain rfl := Option.some.inj (itsFrontier.symm.trans exposed)
        exact List.mem_append_left _ present
      · exact List.mem_append_right _ ((origins menu).mpr ⟨other, inRest, visible, itsFrontier, present⟩)

private def combine [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {width : Nat} (frontier : Fin width → Option (List (Head Role Label SortName (Fin width))))
    (key : BitVec width) : Option (Head Role Label SortName (BitVec width)) := do
  let menus ← collectMenus frontier (subsetMembers key)
  let first :: rest := menus | none
  mergeHeadFamily (· ||| ·) (first.map singleton) (rest.map (Head.map singleton))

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

section Heads

variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
variable (graph : Graph (Channel Role) Label SortName) (role : Role)

local notation "SourceHead" => Head Role Label SortName (Fin graph.size)
local notation "SubsetHead" => Head Role Label SortName (BitVec graph.size)

/-- A singleton with exactly one visible frontier menu keeps that menu and
encodes each successor as a singleton. -/
theorem fullHead_singleton_frontier {state : Fin graph.size} {head : SourceHead}
    (frontier : graph.ExposesFrontier role state [head]) :
    graph.fullHead role (BitVec.twoPow graph.size state.val) =
      some (head.map fun next => BitVec.twoPow graph.size next.val) := by
  change graph.fullHead role (singleton state) = some (head.map singleton)
  have members : subsetMembers (singleton state) = [state] := by
    have here : state ∈ subsetMembers (singleton state) := mem_subsetMembers.mpr (mem_singleton_subset.mpr rfl)
    have unique : (subsetMembers (singleton state)).Nodup :=
      (List.filter_sublist).nodup (List.nodup_finRange _)
    cases shown : subsetMembers (singleton state) with
    | nil => rw [shown] at here; cases here
    | cons first rest =>
      have firstIn : first ∈ subsetMembers (singleton state) := shown.symm ▸ List.mem_cons_self
      obtain rfl : state = first := mem_singleton_subset.mp (mem_subsetMembers.mp firstIn)
      cases more : rest with
      | nil => rfl
      | cons other later =>
        have otherIn : other ∈ subsetMembers (singleton state) := by
          rw [shown, more]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        obtain rfl : state = other := mem_singleton_subset.mp (mem_subsetMembers.mp otherIn)
        rw [shown, more] at unique
        exact ((List.nodup_cons.mp unique).1 List.mem_cons_self).elim
  have visible := (graph.frontiers_iff role).mpr frontier
  simp [fullHead, combine, members, collectMenus, visible]

/-- A menu contributed by a member of the subset, after traversing hidden prefixes. -/
def FrontierMenu (key : BitVec graph.size) (menu : SourceHead) : Prop :=
  ∃ state, key.getLsb state = true ∧ ∃ exposed, graph.ExposesFrontier role state exposed ∧ menu ∈ exposed

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem collected_frontier_menus {key : BitVec graph.size} {menus : List SourceHead}
    (found : collectMenus (graph.frontiers role) (subsetMembers key) = some menus) (menu : SourceHead) :
    menu ∈ menus ↔ graph.FrontierMenu role key menu := by
  rw [(collectMenus_spec found).2 menu]
  constructor
  · rintro ⟨state, member, exposed, output, present⟩
    exact ⟨state, (mem_subsetMembers.mp member), exposed, (graph.frontiers_iff role).mp output, present⟩
  · rintro ⟨state, member, exposed, output, present⟩
    exact ⟨state, mem_subsetMembers.mpr member, exposed, (graph.frontiers_iff role).mpr output, present⟩

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
theorem FrontierMenu.distinct_labels {key : BitVec graph.size} {menu : SourceHead}
    (origin : graph.FrontierMenu role key menu) : (menu.alternatives.map Alternative.label).Nodup := by
  obtain ⟨_, _, _, exposed, offered⟩ := origin
  exact exposed.distinct_labels graph role _ offered

private theorem fullHead_data {key : BitVec graph.size} {result : SubsetHead}
    (success : graph.fullHead role key = some result) :
    ∃ first rest, collectMenus (graph.frontiers role) (subsetMembers key) = some (first :: rest) ∧
      mergeHeadFamily (· ||| ·) (first.map singleton) (rest.map (Head.map singleton)) = some result := by
  unfold fullHead combine at success
  obtain ⟨menus, collected, merged⟩ := Option.bind_eq_some_iff.mp success
  cases menus with
  | nil => cases merged
  | cons first rest => exact ⟨first, rest, collected, merged⟩

theorem fullHead_ready {key : BitVec graph.size} {result : SubsetHead}
    (success : graph.fullHead role key = some result) :
    ∀ state, key.getLsb state = true → graph.HeadReady role state := by
  obtain ⟨_, _, found, _⟩ := fullHead_data graph role success
  exact fun state member => (graph.frontiers_isSome_iff role).mp
    ((collectMenus_spec found).1 state (mem_subsetMembers.mpr member))

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem mapped_menus_distinct {key : BitVec graph.size} {menus : List SourceHead}
    (found : collectMenus (graph.frontiers role) (subsetMembers key) = some menus) :
    ∀ menu ∈ menus.map (Head.map singleton), (menu.alternatives.map Alternative.label).Nodup := by
  intro menu present
  obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
  rw [Head.map_labels]
  exact ((collected_frontier_menus graph role found original).mp offered).distinct_labels graph role

/-- Each visible head is a bound of all contributing menus. Continuations
relate to the subset containing the original target. -/
theorem fullHead_lower {key : BitVec graph.size} {result : SubsetHead}
    (success : graph.fullHead role key = some result) :
    (result.alternatives.map Alternative.label).Nodup ∧
      ∀ menu, graph.FrontierMenu role key menu →
        Head.Half (fun subset target => subset.getLsb target = true) result menu := by
  obtain ⟨first, rest, collected, merged⟩ := fullHead_data graph role success
  let includes (larger smaller : BitVec graph.size) :=
    ∀ state, smaller.getLsb state = true → larger.getLsb state = true
  have reflexive (key) : includes key key := fun _ present => present
  have left (a b) : includes (a ||| b) a := fun _ present => mem_union.mpr (.inl present)
  have right (a b) : includes (a ||| b) b := fun _ present => mem_union.mpr (.inr present)
  have transitive {a b c} (first : includes a b) (second : includes b c) : includes a c :=
    fun state present => first state (second state present)
  obtain ⟨distinct, covers⟩ := mergeHeadFamily_lower (· ||| ·) reflexive left right transitive
    (mapped_menus_distinct graph role collected) merged
  refine ⟨distinct, ?_⟩
  intro menu contributed
  have offered := (collected_frontier_menus graph role collected menu).mpr contributed
  have below := covers (menu.map singleton) (List.mem_map_of_mem offered)
  exact (below.unmap_right singleton).mono (fun {key state} bound => bound state (mem_singleton_subset.mpr rfl))

/-- A common head witness forces the subset head to exist. It also bounds
each grouped successor whenever it bounds all of the corresponding targets. -/
theorem fullHead_of_common {Witness : Type} {key : BitVec graph.size}
    {witness : Head Role Label SortName Witness} {related : Witness → Fin graph.size → Prop}
    (nonempty : ∃ state, key.getLsb state = true)
    (ready : ∀ state, key.getLsb state = true → graph.HeadReady role state)
    (distinct : (witness.alternatives.map Alternative.label).Nodup)
    (bounds : ∀ menu, graph.FrontierMenu role key menu → Head.Half related witness menu) :
    ∃ result, graph.fullHead role key = some result ∧ Head.Half
      (fun next subset => ∀ state, subset.getLsb state = true → related next state) witness result := by
  have total : ∀ state ∈ subsetMembers key, (graph.frontiers role state).isSome :=
    fun state present => (graph.frontiers_isSome_iff role).mpr (ready state (mem_subsetMembers.mp present))
  obtain ⟨menus, collected⟩ := Option.isSome_iff_exists.mp (collectMenus_of_total total)
  have notEmpty : menus ≠ [] := by
    obtain ⟨state, member⟩ := nonempty
    obtain ⟨exposed, found⟩ := Option.isSome_iff_exists.mp (total state (mem_subsetMembers.mpr member))
    have visible := (graph.frontiers_sound role found).nonempty graph role
    cases exposed with
    | nil => exact (visible rfl).elim
    | cons first rest =>
      have offered := (collected_frontier_menus graph role collected first).mpr
        ⟨state, member, _, graph.frontiers_sound role found, List.mem_cons_self⟩
      rintro rfl
      exact List.not_mem_nil offered
  cases menus with
  | nil => exact (notEmpty rfl).elim
  | cons first rest =>
    let groupedBound (next : Witness) (subset : BitVec graph.size) :=
      ∀ state, subset.getLsb state = true → related next state
    have group {x a b} (left : groupedBound x a) (right : groupedBound x b) : groupedBound x (a ||| b) := by
      intro state present
      rcases mem_union.mp present with inLeft | inRight
      · exact left state inLeft
      · exact right state inRight
    have allBounds : ∀ menu ∈ (first :: rest).map (Head.map singleton), Head.Half groupedBound witness menu := by
      intro menu offered
      obtain ⟨source, present, rfl⟩ := List.mem_map.mp offered
      apply (bounds source ((collected_frontier_menus graph role collected source).mp present)).map_right singleton
      intro next state related here member
      obtain rfl := mem_singleton_subset.mp member
      exact related
    obtain ⟨result, merged, bound⟩ := mergeHeadFamily_of_common (· ||| ·) group distinct
      (mapped_menus_distinct graph role collected) allBounds
    refine ⟨result, ?_, bound⟩
    unfold fullHead combine
    rw [collected]
    exact merged

theorem fullHead_successors_nonempty {key : BitVec graph.size} {result : SubsetHead}
    (success : graph.fullHead role key = some result) :
    ∀ alt ∈ result.alternatives, ∃ state, alt.next.getLsb state = true := by
  obtain ⟨first, rest, _, merged⟩ := fullHead_data graph role success
  apply mergeHeadFamily_keeps_successors (· ||| ·) (valid := fun key => ∃ state, key.getLsb state = true)
    (fun ⟨s, present⟩ _ => ⟨s, mem_union.mpr (.inl present)⟩) _ merged
  intro menu offered alt present
  change menu ∈ (first :: rest).map (Head.map singleton) at offered
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp offered
  rw [Head.alternatives_map] at present
  obtain ⟨before, _, rfl⟩ := List.mem_map.mp present
  exact ⟨before.next, mem_singleton_subset.mpr rfl⟩

theorem fullHead_nonempty_subset {key : BitVec graph.size} {result : SubsetHead}
    (success : graph.fullHead role key = some result) :
    ∃ state, key.getLsb state = true := by
  obtain ⟨first, rest, found, _⟩ := fullHead_data graph role success
  obtain ⟨state, present, _⟩ := (collected_frontier_menus graph role found first).mp List.mem_cons_self
  exact ⟨state, present⟩

end Heads

/-- Project a role from a single control state, using full receive merges
and exact send menus. -/
def projectAt [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) (start : Fin graph.size) : Option (Local.Graph Role Label SortName) :=
  let root := singleton start
  let explored := visit (graph.fullHead role) root [root] [] List.nodup_nil
    (by simp) (.inr List.mem_cons_self) (by simp)
  match explored with
  | none => none
  | some table => some table.toGraph

/-- Full-merge projection from the graph's initial state. -/
def projectFull [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    (graph : Graph (Channel Role) Label SortName) (role : Role) : Option (Local.Graph Role Label SortName) :=
  graph.projectAt role graph.start

/-- Every linked edge uses the target subset computed for its menu. This holds
at the start and at every reachable state, including cycles. -/
theorem projectAt_respects_heads [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role} {endpoint : Local.Graph Role Label SortName}
    {start : Fin graph.size} (success : graph.projectAt role start = some endpoint) :
    ∃ encode : endpoint.State → BitVec graph.size,
      encode endpoint.start = BitVec.twoPow graph.size start.val ∧
      ∀ state, graph.fullHead role (encode state) = some ((endpoint.head state).map encode) := by
  unfold projectAt at success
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

theorem projectFull_respects_heads [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role} {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    ∃ encode : endpoint.State → BitVec graph.size,
      encode endpoint.start = BitVec.twoPow graph.size graph.start.val ∧
      ∀ state, graph.fullHead role (encode state) = some ((endpoint.head state).map encode) :=
  projectAt_respects_heads success

/-- Each edge in a projected endpoint covers the corresponding frontier
menus, with distinct labels and finite exposures at every represented state. -/
theorem projectFull_frontier_bounds [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role} {endpoint : Local.Graph Role Label SortName}
    (success : graph.projectFull role = some endpoint) :
    endpoint.WellFormed ∧ ∃ encode : endpoint.State → BitVec graph.size,
      encode endpoint.start = BitVec.twoPow graph.size graph.start.val ∧
      ∀ state,
        (∀ source, (encode state).getLsb source = true → graph.HeadReady role source) ∧
        ∀ menu, graph.FrontierMenu role (encode state) menu → Head.Half
          (fun target source => (encode target).getLsb source = true) (endpoint.head state) menu := by
  obtain ⟨encode, root, heads⟩ := projectFull_respects_heads success
  refine ⟨?_, encode, root, ?_⟩
  · intro state
    simpa only [Head.map_labels] using (graph.fullHead_lower role (heads state)).1
  · intro state
    refine ⟨graph.fullHead_ready role (heads state), ?_⟩
    intro menu contributed
    exact ((graph.fullHead_lower role (heads state)).2 menu contributed).unmap_left encode

/-- A set of subsets containing the initial one, with a defined head and
all target subsets inside the set, is enough for full projection to succeed. -/
theorem projectAt_of_head_closed [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role} {start : Fin graph.size}
    (invariant : BitVec graph.size → Prop) (root : invariant (BitVec.twoPow graph.size start.val))
    (progress : ∀ key, invariant key → ∃ head, graph.fullHead role key = some head ∧
      ∀ alt ∈ head.alternatives, invariant alt.next) :
    (graph.projectAt role start).isSome := by
  unfold projectAt
  dsimp only
  have succeeds := visit_of_closed (graph.fullHead role) (singleton start) invariant progress
    [singleton start] [] List.nodup_nil (by simp) (.inr List.mem_cons_self) (by simp)
    (fun key member => (List.mem_singleton.mp member).symm ▸ root)
  split
  · rename_i missing
    rw [missing] at succeeds
    cases succeeds
  · rfl

theorem projectFull_of_head_closed [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]
    {graph : Graph (Channel Role) Label SortName} {role : Role}
    (invariant : BitVec graph.size → Prop) (root : invariant (BitVec.twoPow graph.size graph.start.val))
    (progress : ∀ key, invariant key → ∃ head, graph.fullHead role key = some head ∧
      ∀ alt ∈ head.alternatives, invariant alt.next) :
    (graph.projectFull role).isSome :=
  projectAt_of_head_closed invariant root progress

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

/-- The selected graph's well-formed menus remain label-deterministic
when reified into scoped syntax. -/
theorem projectFull_distinctLabels {role : Role} {protocol : Scoped.Global Role Label SortName 0}
    {type : Scoped.Local Role Label SortName 0} (success : projectFull role protocol = some type) :
    type.distinctLabels := by
  cases compiled : Control.compile protocol with
  | error => simp [projectFull, compiled] at success
  | ok graph =>
    cases projected : graph.projectFull role with
    | none => simp [projectFull, compiled, projected] at success
    | some endpoint =>
      have same : endpoint.reify endpoint.start = type := by simpa [projectFull, compiled, projected] using success
      exact same ▸ endpoint.reify_distinct (Control.Graph.projectFull_frontier_bounds projected).1 endpoint.start

end Mpst.Scoped.Global
