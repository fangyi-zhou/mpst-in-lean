import Mpst.Scoped.Merge.RegularLocal
import Mpst.Scoped.Syntax.Substitution
import Mpst.Scoped.Syntax.Validation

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

local notation "T" => Term Guard Label SortName
local notation "C" => T 0

/-- Correspondence of alternatives in source order, retaining both labels and payloads. -/
inductive MenuMatches {State : Type} (related : C → State → Prop) :
    List (Alternative Label SortName State) → Branches Guard Label SortName 0 → Prop where
  | nil : MenuMatches related [] .nil
  | cons : related next target → MenuMatches related offered rest →
      MenuMatches related (⟨label, sorts, target⟩ :: offered) (.cons label sorts next rest)

theorem MenuMatches.labels {State : Type} {related : C → State → Prop}
    {menu : List (Alternative Label SortName State)} {branches : Branches Guard Label SortName 0}
    (paired : MenuMatches related menu branches) : menu.map Alternative.label = branches.labels := by
  induction paired with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Branches.labels, ih]

/-- A graph node and an exposed scoped head have identical menus and
corresponding continuations in every branch. -/
inductive Node.Matches {State : Type} (related : C → State → Prop) :
    Node Guard Label SortName State → C → Prop where
  | end : Matches related .end .end
  | branch (next : related continuation first.next)
      (rest : MenuMatches related offered branches) :
    Matches related (.branch action first offered distinct)
      (.branch action first.label first.sorts continuation branches)

mutual
  /-- Close each visible source occurrence in the lexical environment of its
  allocation block. This table is used only in the correctness proof. -/
  private def viewsFrom : {depth : Nat} → (Fin depth → C) → (term : T depth) → Vector C (count term)
    | _, _, .end => Vector.singleton .end
    | _, _, .var _ => #v[]
    | _, sigma, .mu body => viewsFrom (Fin.cases ((Term.mu body).substitute sigma) sigma) body
    | _, sigma, .branch action label sorts first rest =>
      Vector.singleton ((Term.branch action label sorts first rest).substitute sigma) ++
        viewsFrom sigma first ++ viewsRest sigma rest

  private def viewsRest :
      {depth : Nat} → (Fin depth → C) → (rest : Branches Guard Label SortName depth) → Vector C (countRest rest)
    | _, _, .nil => #v[]
    | _, sigma, .cons _ _ next rest => viewsFrom sigma next ++ viewsRest sigma rest
end

private def ViewsAgree {size length : Nat} (view : Fin size → C) (offset : Nat)
    (cells : Vector C length) : Prop :=
  ∀ (absolute : Fin size) (i : Nat) (bound : i < length), absolute.val = offset + i → view absolute = cells[i]

private theorem ViewsAgree.prefix {size n m : Nat} {view : Fin size → C} {offset : Nat}
    {first : Vector C n} {second : Vector C m} (agrees : ViewsAgree view offset (first ++ second)) :
    ViewsAgree view offset first := by
  intro index i within atOffset
  simpa only [Vector.getElem_append_left within] using agrees index i (by omega) atOffset

private theorem ViewsAgree.suffix {size n m : Nat} {view : Fin size → C} {offset : Nat}
    {first : Vector C n} {second : Vector C m} (agrees : ViewsAgree view offset (first ++ second)) :
    ViewsAgree view (offset + n) second := by
  intro index i within atOffset
  have aligned := agrees index (n + i) (by omega) (by omega)
  rw [Vector.getElem_append_right _ (by omega : n ≤ n + i)] at aligned
  simpa only [Nat.add_sub_cancel_left] using aligned

private def RowsMatch {size length : Nat} (view : Fin size → C)
    (nodes : Vector (Node Guard Label SortName (Fin size)) length) (cells : Vector C length) : Prop :=
  ∀ i (bound : i < length), nodes[i].Matches (fun term state => term.Exposes (view state)) cells[i]

private theorem RowsMatch.singleton {size : Nat} {view : Fin size → C}
    {node : Node Guard Label SortName (Fin size)} {cell : C}
    (matched : node.Matches (fun term state => term.Exposes (view state)) cell) :
    RowsMatch view (Vector.singleton node) (Vector.singleton cell) := by
  intro i within
  have zero : i = 0 := by omega
  subst i
  exact matched

private theorem RowsMatch.append {size n m : Nat} {view : Fin size → C}
    {nodes : Vector (Node Guard Label SortName (Fin size)) n} {more : Vector (Node Guard Label SortName (Fin size)) m}
    {cells : Vector C n} {later : Vector C m}
    (left : RowsMatch view nodes cells) (right : RowsMatch view more later) :
    RowsMatch view (nodes ++ more) (cells ++ later) := by
  intro i within
  by_cases earlier : i < n
  · simpa only [Vector.getElem_append_left earlier] using left i earlier
  · have past : n ≤ i := Nat.le_of_not_lt earlier
    simpa only [Vector.getElem_append_right within past] using right (i - n) (by omega)

private structure Resolves {depth size : Nat} (scope : Scope depth size) (sigma : Fin depth → C)
    (view : Fin size → C) (term : T depth) : Prop where
  assigned : ∀ {index state}, scope index = some state → (sigma index).Exposes (view state)
  pending : ∀ {index head}, scope index = none → (term.substitute sigma).Exposes head → (sigma index).Exposes head

private theorem Resolves.enter {depth size : Nat} {scope : Scope depth size} {sigma : Fin depth → C}
    {view : Fin size → C} {body : T (depth + 1)} (resolves : Resolves scope sigma view (.mu body)) :
    Resolves (Fin.cases none scope) (Fin.cases ((Term.mu body).substitute sigma) sigma) view body := by
  have exposed {head : C}
      (next : (body.substitute (Fin.cases ((Term.mu body).substitute sigma) sigma)).Exposes head) :
      ((Term.mu body).substitute sigma).Exposes head := by
    apply Term.Exposes.unfold
    rw [Term.unfold_liftSubstitution]
    exact next
  constructor
  · intro index state
    refine Fin.cases ?_ (fun i => ?_) index
    · simp
    · simpa only [Fin.cases_succ] using @resolves.assigned i state
  · intro index head
    refine Fin.cases ?_ (fun i => ?_) index
    · exact fun _ seen => exposed seen
    · exact fun missing seen => resolves.pending (by simpa only [Fin.cases_succ] using missing) (exposed seen)

private theorem Resolves.afterSource {depth size : Nat} {scope : Scope depth size} {sigma : Fin depth → C}
    {view : Fin size → C} {source : Fin size} {term : T depth}
    (resolves : Resolves scope sigma view term) (seen : (term.substitute sigma).Exposes (view source)) :
    ∀ next, Resolves (fun i => (scope i).or (some source)) sigma view next := by
  intro next
  have assigned (i : Fin depth) :
      ∃ s, (scope i).or (some source) = some s ∧ (sigma i).Exposes (view s) := by
    cases claim : scope i with
    | none => exact ⟨source, rfl, resolves.pending claim seen⟩
    | some target => exact ⟨target, rfl, resolves.assigned claim⟩
  constructor
  · intro i target found
    obtain ⟨chosen, same, exposed⟩ := assigned i
    obtain rfl := Option.some.inj (same.symm.trans found)
    exact exposed
  · intro i _ missing _
    obtain ⟨_, known, _⟩ := assigned i
    rw [known] at missing
    cases missing

private theorem except_bind_success {A B : Type} {step : Except CompileError A} {next : A → Except CompileError B}
    {result : B} (success : (step >>= next) = .ok result) :
    ∃ value, step = .ok value ∧ next value = .ok result := by
  cases step with
  | error error => cases success
  | ok value => exact ⟨value, rfl, success⟩

section CompilerProof

variable [DecidableEq Label]

mutual
  private theorem compileFrom_sound : ∀ {size depth : Nat} (term : T depth)
      {scope : Scope depth size} {sigma : Fin depth → C} {view : Fin size → C}
      {offset : Nat} {fits : offset + count term ≤ size} {root : Fin size}
      {nodes : Vector (Node Guard Label SortName (Fin size)) (count term)},
      Resolves scope sigma view term → ViewsAgree view offset (viewsFrom sigma term) →
      compileFrom scope offset term fits = .ok (root, nodes) →
        (term.substitute sigma).Exposes (view root) ∧ RowsMatch view nodes (viewsFrom sigma term)
    | _, _, .end => by
      rename_i offset size depth scope sigma view fits root nodes
      intro resolves agrees success
      rw [compileFrom] at success
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj success)
      refine ⟨?_, RowsMatch.singleton .end⟩
      have atEnd := agrees ⟨offset, by simp only [count] at fits; omega⟩ 0 (by simp [count]) (by simp)
      rw [atEnd]
      exact .end
    | _, _, .var index => by
      rename_i offset size depth scope sigma view fits root nodes
      intro resolves agrees success
      rw [compileFrom] at success
      cases value : scope index with
      | none => simp only [value] at success; cases success
      | some target =>
        rw [value] at success
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj success)
        exact ⟨resolves.assigned value, fun i impossible => (Nat.not_lt_zero i impossible).elim⟩
    | _, _, .mu body => by
      rename_i offset size depth scope sigma view fits root nodes
      intro resolves agrees success
      rw [compileFrom] at success
      obtain ⟨exposed, matched⟩ := compileFrom_sound body resolves.enter agrees success
      refine ⟨.unfold ?_, matched⟩
      rw [Term.unfold_liftSubstitution]
      exact exposed
    | _, _, .branch action label sorts first rest => by
      rename_i offset size depth scope sigma view fits root nodes
      intro resolves agrees success
      rw [compileFrom] at success
      by_cases valid : (label :: rest.labels).Nodup
      · rw [dite_eq_left valid] at success
        obtain ⟨⟨target, child⟩, foundFirst, afterFirst⟩ := except_bind_success success
        obtain ⟨tail, foundRest, finished⟩ := except_bind_success afterFirst
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj finished)
        let source : Fin size := ⟨offset, by simp only [count] at fits; omega⟩
        rw [viewsFrom] at agrees
        have viewHere := agrees.prefix.prefix source 0 (by decide) (by simp [source])
        have exposed : ((Term.branch action label sorts first rest).substitute sigma).Exposes (view source) := by
          rw [viewHere]
          exact .branch
        have nextScope := resolves.afterSource exposed
        obtain ⟨firstCovered, firstRows⟩ :=
          compileFrom_sound first (nextScope first) agrees.prefix.suffix foundFirst
        have tailAgrees : ViewsAgree view (offset + 1 + count first) (viewsRest sigma rest) := by
          simpa only [Nat.add_assoc] using agrees.suffix
        obtain ⟨restCovered, restRows⟩ := compileRest_sound rest nextScope tailAgrees foundRest
        refine ⟨exposed, ?_⟩
        rw [viewsFrom]
        exact ((RowsMatch.singleton (.branch firstCovered restCovered)).append firstRows).append restRows
      · rw [dite_eq_right valid] at success
        cases success

  private theorem compileRest_sound : ∀ {size depth : Nat} (rest : Branches Guard Label SortName depth)
      {scope : Scope depth size} {sigma : Fin depth → C} {view : Fin size → C}
      {offset : Nat} {fits : offset + countRest rest ≤ size}
      {built : CompiledBranches Guard Label SortName size (countRest rest) rest.labels},
      (∀ next, Resolves scope sigma view next) → ViewsAgree view offset (viewsRest sigma rest) →
      compileRest scope offset rest fits = .ok built →
        MenuMatches (fun term state => term.Exposes (view state)) built.offered (rest.substitute sigma) ∧
        RowsMatch view built.nodes (viewsRest sigma rest)
    | _, _, .nil => by
      rename_i offset size depth scope sigma view fits built
      intro resolves agrees success
      rw [compileRest] at success
      cases success
      exact ⟨.nil, fun i impossible => (Nat.not_lt_zero i impossible).elim⟩
    | _, _, .cons label sorts next rest => by
      rename_i offset size depth scope sigma view fits built
      intro resolves agrees success
      rw [compileRest] at success
      obtain ⟨⟨target, child⟩, foundFirst, afterFirst⟩ := except_bind_success success
      obtain ⟨tail, foundRest, finished⟩ := except_bind_success afterFirst
      cases Except.ok.inj finished
      rw [viewsRest] at agrees
      obtain ⟨nextCovered, nextRows⟩ :=
        compileFrom_sound next (resolves next) agrees.prefix foundFirst
      obtain ⟨restCovered, restRows⟩ := compileRest_sound rest resolves agrees.suffix foundRest
      exact ⟨.cons nextCovered restCovered, nextRows.append restRows⟩
end

/-- A successfully compiled graph exposes the same heads as its scoped
source. Each edge goes to a view of the original scoped continuation. -/
theorem compile_respects_heads {term : C} {graph : Graph Guard Label SortName}
    (success : compile term = .ok graph) :
    ∃ view : Fin graph.size → C, term.Exposes (view graph.start) ∧
      ∀ state, (graph.head state).Matches (fun continuation target => continuation.Exposes (view target)) (view state) := by
  unfold compile at success
  obtain ⟨⟨start, nodes⟩, built, finished⟩ := except_bind_success success
  have same := Except.ok.inj finished
  subst graph
  let view := (viewsFrom (Fin.elim0 : Fin 0 → C) term).get
  have aligns : ViewsAgree view 0 (viewsFrom Fin.elim0 term) := by
    intro state i bound located
    simp only [Nat.zero_add] at located
    change (viewsFrom Fin.elim0 term)[state.val] = (viewsFrom Fin.elim0 term)[i]
    simp only [located]
  have resolves : Resolves Fin.elim0 Fin.elim0 view term :=
    ⟨fun {index} => index.elim0, fun {index} => index.elim0⟩
  obtain ⟨exposed, matched⟩ := compileFrom_sound term resolves aligns built
  rw [Term.substitute_closed] at exposed
  exact ⟨view, exposed, fun state => matched state.val state.isLt⟩

private theorem scopeFlags_enter {size depth : Nat} (scope : Scope depth size) :
    (fun i : Fin (depth + 1) =>
      (Fin.cases (motive := fun _ => Option (Fin size)) none scope i).isSome) =
      (fun i => Fin.cases (motive := fun _ => Bool) false (fun j => (scope j).isSome) i) := by
  funext index
  refine Fin.cases ?_ (fun i => ?_) index
  · rfl
  · simp only [Fin.cases_succ]

private theorem scopeFlags_assign {size depth : Nat} (scope : Scope depth size) (source : Fin size) :
    (fun i => ((scope i).or (some source)).isSome) = fun _ => true := by
  funext index
  cases scope index <;> rfl

mutual
  private theorem compileFrom_accepts : ∀ {size depth : Nat} (term : T depth)
      (scope : Scope depth size) (offset : Nat) (fits : offset + count term ≤ size),
      term.guardedFrom (fun i => (scope i).isSome) → term.distinctLabels →
      ∃ result, compileFrom scope offset term fits = .ok result
    | _, _, .end, _, _, _, _, _ => ⟨_, by rw [compileFrom]⟩
    | _, _, .var index, scope, offset, fits, guarded, _ => by
      have known : (scope index).isSome := guarded
      obtain ⟨target, bound⟩ := Option.isSome_iff_exists.mp known
      exact ⟨(target, #v[]), by rw [compileFrom, bound]⟩
    | _, _, .mu body, scope, offset, fits, guarded, unique => by
      rw [compileFrom]
      apply compileFrom_accepts body _ offset fits _ unique
      rw [scopeFlags_enter]
      exact guarded
    | size, _, .branch action label sorts next rest, scope, offset, fits, guarded, unique => by
      have checked : (decide (label :: rest.labels).Nodup && next.distinctLabels && rest.distinctAlternatives) = true :=
        unique
      obtain ⟨left, restLabels⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨distinct, nextLabels⟩ := Bool.and_eq_true_iff.mp left
      have distinct : (label :: rest.labels).Nodup := of_decide_eq_true distinct
      obtain ⟨nextGuarded, restGuarded⟩ := Bool.and_eq_true_iff.mp guarded
      have space : offset + 1 + count next + countRest rest ≤ size := by
        simpa only [count, ← Nat.add_assoc] using fits
      let source : Fin size := ⟨offset, by omega⟩
      let guardedScope := fun i => (scope i).or (some source)
      have scopedNext : next.guardedFrom (fun i => (guardedScope i).isSome) := by
        rw [scopeFlags_assign]
        exact nextGuarded
      obtain ⟨⟨target, child⟩, foundFirst⟩ :=
        compileFrom_accepts next guardedScope (offset + 1) (by omega) scopedNext nextLabels
      obtain ⟨tail, foundRest⟩ :=
        compileRest_accepts rest guardedScope (offset + 1 + count next) space (scopeFlags_assign scope source)
          restGuarded restLabels
      rw [compileFrom, dite_eq_left distinct]
      dsimp only [guardedScope, source] at foundFirst foundRest
      dsimp only
      rw [foundFirst]
      change ∃ result, (compileRest _ _ rest _ >>= _) = .ok result
      rw [foundRest]
      exact ⟨_, rfl⟩

  private theorem compileRest_accepts : ∀ {size depth : Nat} (rest : Branches Guard Label SortName depth)
      (scope : Scope depth size) (offset : Nat) (fits : offset + countRest rest ≤ size),
      (fun i => (scope i).isSome) = (fun _ => true) →
      rest.guarded → rest.distinctAlternatives →
      ∃ result, compileRest scope offset rest fits = .ok result
    | _, _, .nil, _, _, _, _, _, _ => ⟨_, by rw [compileRest]⟩
    | size, _, .cons label sorts next rest, scope, offset, fits, assigned, guarded, unique => by
      obtain ⟨nextGuarded, restGuarded⟩ := Bool.and_eq_true_iff.mp guarded
      obtain ⟨nextLabels, restLabels⟩ := Bool.and_eq_true_iff.mp unique
      have space : offset + count next + countRest rest ≤ size := by
        simpa only [countRest, ← Nat.add_assoc] using fits
      have scopedNext : next.guardedFrom (fun i => (scope i).isSome) := by
        rw [assigned]
        exact nextGuarded
      obtain ⟨⟨target, child⟩, foundFirst⟩ :=
        compileFrom_accepts next scope offset (by omega) scopedNext nextLabels
      obtain ⟨tail, foundRest⟩ :=
        compileRest_accepts rest scope (offset + count next) space assigned restGuarded restLabels
      rw [compileRest, foundFirst]
      change ∃ result, (compileRest _ _ rest _ >>= _) = .ok result
      rw [foundRest]
      exact ⟨_, rfl⟩
end

/-- Closed guarded types with distinct labels compile successfully. -/
theorem compile_accepts {term : C} (guarded : term.guarded) (unique : term.distinctLabels) :
    ∃ graph, compile term = .ok graph := by
  have initialized : term.guardedFrom (fun i => ((Fin.elim0 i : Option (Fin (count term)))).isSome) := by
    have empty : (fun i : Fin 0 => ((Fin.elim0 i : Option (Fin (count term)))).isSome) = fun _ => true :=
      funext fun i => i.elim0
    rw [empty]
    exact guarded
  obtain ⟨⟨root, nodes⟩, found⟩ := compileFrom_accepts term Fin.elim0 0 (by simp) initialized unique
  exact ⟨⟨count term, root, nodes.get⟩, by rw [compile, found]; rfl⟩

end CompilerProof

variable {Role : Type}

private def Node.toLocalHead {State : Type} : Node (Direction × Role) Label SortName State →
    Local.Head Role Label SortName State
  | .end => .end
  | .branch (direction, peer) first rest _ => .choice direction peer first rest

/-- Use the same compiled control graph as a directed local graph. -/
def Graph.toLocal (graph : Graph (Direction × Role) Label SortName) : Local.Graph Role Label SortName where
  State := Fin graph.size
  states := List.finRange graph.size
  allStates := List.mem_finRange
  stateEq := inferInstance
  start := graph.start
  head state := (graph.head state).toLocalHead

theorem Graph.toLocal_wellFormed (graph : Graph (Direction × Role) Label SortName) : graph.toLocal.WellFormed := by
  intro state
  change ((graph.head state).toLocalHead.alternatives.map Alternative.label).Nodup
  cases graph.head state with
  | «end» => exact List.nodup_nil
  | branch action first rest unique => exact unique

theorem MenuMatches.same_offers {State : Type} {related : C → State → Prop}
    {offered : List (Alternative Label SortName State)} {branches : Branches Guard Label SortName 0}
    (matched : MenuMatches related offered branches) :
    Local.Includes related branches.alternatives offered ∧
    Local.Includes (fun state term => related term state) offered branches.alternatives := by
  induction matched with
  | nil => exact ⟨fun _ impossible => (List.not_mem_nil impossible).elim,
      fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | cons enters _ ih =>
    refine ⟨?_, ?_⟩
    · intro alt present
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨_, List.mem_cons_self, rfl, rfl, enters⟩
      · obtain ⟨target, found, label, sorts, next⟩ := ih.1 alt later
        exact ⟨target, List.mem_cons_of_mem _ found, label, sorts, next⟩
    · intro alt present
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨_, List.mem_cons_self, rfl, rfl, enters⟩
      · obtain ⟨target, found, label, sorts, next⟩ := ih.2 alt later
        exact ⟨target, List.mem_cons_of_mem _ found, label, sorts, next⟩

private theorem Node.Matches.local_halves {State : Type}
    {related : Scoped.Local Role Label SortName 0 → State → Prop}
    {node : Node (Direction × Role) Label SortName State} {type : Scoped.Local Role Label SortName 0}
    (matched : node.Matches related type) :
    ∃ head, Local.headView type = some head ∧ Local.Head.Half related head node.toLocalHead ∧
      Local.Head.Half (fun state term => related term state) node.toLocalHead head := by
  cases matched with
  | «end» => exact ⟨.end, rfl, .end, .end⟩
  | @branch continuation offered branches action first _ enters rest =>
    obtain ⟨direction, peer⟩ := action
    have all : MenuMatches related (first :: offered) (.cons first.label first.sorts continuation branches) :=
      .cons enters rest
    obtain ⟨forth, back⟩ := all.same_offers
    cases direction
    · exact ⟨_, rfl, .send forth back, .send back forth⟩
    · exact ⟨_, rfl, .receive back, .receive forth⟩

/-- Compiling a local type preserves and reflects its half-subtype behavior. -/
theorem compile_local_equivalent [DecidableEq Label] {type : Scoped.Local Role Label SortName 0}
    {graph : Graph (Direction × Role) Label SortName} (success : compile type = .ok graph) :
    Local.HalfSub Local.observes graph.toLocal.observe type graph.start ∧
    Local.HalfSub graph.toLocal.observe Local.observes graph.start type := by
  obtain ⟨view, initial, heads⟩ := compile_respects_heads success
  constructor
  · apply Local.HalfSub.coinduct Local.observes graph.toLocal.observe
      (fun term state => term.Exposes (view state)) ?_ type graph.start initial
    intro term state related
    obtain ⟨head, visible, bound, _⟩ := (heads state).local_halves
    exact ⟨head, _, ⟨_, related, visible⟩, rfl, bound⟩
  · apply Local.HalfSub.coinduct graph.toLocal.observe Local.observes
      (fun state term => term.Exposes (view state)) ?_ graph.start type initial
    intro state term related
    obtain ⟨head, visible, _, bound⟩ := (heads state).local_halves
    exact ⟨_, head, rfl, ⟨_, related, visible⟩, bound⟩

end Mpst.Scoped.Control
