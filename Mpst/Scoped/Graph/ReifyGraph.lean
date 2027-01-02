import Mpst.Scoped.Syntax.NoEndBinder
import Mpst.Scoped.Syntax.BinderLookup
import Mpst.Scoped.Merge.RegularLocal
import Mpst.Scoped.Projection.Recursive
import Mpst.Scoped.Syntax.LocalPeers

attribute [local csimp] Mpst.Scoped.casesDirect_eq

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type}

local notation "L" => Local Role Label SortName

variable (graph : Graph Role Label SortName)

private def binderIndex {depth : Nat} (scope : Fin depth → graph.State) (state : graph.State) :
    Option (Fin depth) :=
  letI := graph.stateEq
  (List.finRange depth).find? (fun i => decide (scope i = state))

private theorem binderIndex_some {depth : Nat} {scope : Fin depth → graph.State} {state : graph.State}
    {index : Fin depth} (found : binderIndex graph scope state = some index) : scope index = state := by
  letI := graph.stateEq
  have agreed := List.find?_some (p := fun i => decide (scope i = state)) found
  exact of_decide_eq_true agreed

private theorem binderIndex_none {depth : Nat} {scope : Fin depth → graph.State} {state : graph.State}
    (missing : binderIndex graph scope state = none) (index : Fin depth) : scope index ≠ state := by
  letI := graph.stateEq
  intro same
  exact List.find?_eq_none.mp missing index (List.mem_finRange index) (decide_eq_true same)

/-- The current binders and the remaining inventory cover all graph states. -/
private def Covered {depth : Nat} (scope : Fin depth → graph.State) (remaining : List graph.State) : Prop :=
  ∀ state, (∃ index, scope index = state) ∨ state ∈ remaining

private theorem Covered.mem_of_missing {depth : Nat} {scope : Fin depth → graph.State}
    {remaining : List graph.State} {state : graph.State} (covered : Covered graph scope remaining)
    (missing : binderIndex graph scope state = none) : state ∈ remaining :=
  (covered state).resolve_left (fun ⟨index, same⟩ => binderIndex_none graph missing index same)

private theorem Covered.extend {depth : Nat} {scope : Fin depth → graph.State}
    {remaining : List graph.State} (covered : Covered graph scope remaining) (state : graph.State) :
    letI := graph.stateEq
    Covered graph (Fin.cases state scope) (remaining.erase state) := by
  letI := graph.stateEq
  intro other
  by_cases same : other = state
  · exact .inl ⟨0, Fin.cases_zero.trans same.symm⟩
  · rcases covered other with ⟨index, occurs⟩ | present
    · exact .inl ⟨index.succ, (Fin.cases_succ index).trans occurs⟩
    · exact .inr ((List.mem_erase_of_ne same).mpr present)

private def branchesOf {State : Type} {depth : Nat} (continuation : State → L depth) :
    List (Alternative Label SortName State) → Branches (Direction × Role) Label SortName depth
  | [] => .nil
  | alt :: rest => .cons alt.label alt.sorts (continuation alt.next) (branchesOf continuation rest)

private theorem branchesOf_substitute {State : Type} {source target : Nat}
    (continuation : State → L source) (sigma : Fin source → L target)
    (alternatives : List (Alternative Label SortName State)) :
    ((branchesOf continuation alternatives).substitute sigma).alternatives =
      alternatives.map (Alternative.map (fun state => (continuation state).substitute sigma)) := by
  induction alternatives with
  | nil => rfl
  | cons alt rest ih =>
    simp only [branchesOf, Branches.substitute, Branches.alternatives, List.map_cons, ih]
    rfl

/-- Bind each state on first visiting it on the current path. A later visit
jumps to that binder, so the result keeps the original graph's back edges. -/
private def reifyFrom {depth : Nat} (scope : Fin depth → graph.State) (remaining : List graph.State)
    (covered : Covered graph scope remaining) (state : graph.State) : L depth :=
  letI := graph.stateEq
  match _found : binderIndex graph scope state with
  | some index => .var index
  | none =>
    match graph.head state with
    | .end => .end
    | .choice direction peer first rest =>
      let continuation next :=
        reifyFrom (Fin.cases state scope) (remaining.erase state) (covered.extend graph state) next
      .mu (.branch (direction, peer) first.label first.sorts (continuation first.next)
        (branchesOf continuation rest))
termination_by remaining.length
decreasing_by
  letI := graph.stateEq

  have present := covered.mem_of_missing graph _found
  rw [List.length_erase_of_mem present]
  cases remaining with
  | nil => cases present
  | cons => simp

private theorem reifyFrom_seen {depth : Nat} {scope : Fin depth → graph.State}
    {remaining : List graph.State} (covered : Covered graph scope remaining) {state : graph.State}
    {index : Fin depth} (found : binderIndex graph scope state = some index) :
    reifyFrom graph scope remaining covered state = .var index := by
  rw [reifyFrom]
  split <;> simp_all

private theorem reifyFrom_fresh {depth : Nat} {scope : Fin depth → graph.State}
    {remaining : List graph.State} (covered : Covered graph scope remaining) {state : graph.State}
    (missing : binderIndex graph scope state = none) :
    letI := graph.stateEq
    reifyFrom graph scope remaining covered state =
      match graph.head state with
      | .end => .end
      | .choice direction peer first rest =>
        let children next := reifyFrom graph (Fin.cases state scope) (remaining.erase state)
          (covered.extend graph state) next
        .mu (.branch (direction, peer) first.label first.sorts (children first.next) (branchesOf children rest)) := by
  dsimp only
  rw [reifyFrom]
  split <;> simp_all

/-- Reify any state as an intrinsically scoped closed local type. -/
def Graph.reify (state : graph.State) : L 0 :=
  reifyFrom graph Fin.elim0 graph.states (fun other => .inr (graph.allStates other)) state

private theorem branchesOf_guarded {State : Type} {depth : Nat}
    (resume : State → L depth) (guarded : ∀ state, (resume state).guarded)
    (alternatives : List (Alternative Label SortName State)) :
    (branchesOf resume alternatives).guarded := by
  induction alternatives with
  | nil => rfl
  | cons alternative rest ih =>
    exact Bool.and_eq_true_iff.mpr ⟨guarded _, ih⟩

private theorem reifyFrom_guarded {depth : Nat} (scope : Fin depth → graph.State)
    (remaining : List graph.State) (covered : Covered graph scope remaining) (state : graph.State) :
    (reifyFrom graph scope remaining covered state).guarded := by
  induction depth, scope, remaining, covered, state using reifyFrom.induct graph with
  | case1 _ _ _ covered _ _ found =>
    rw [reifyFrom_seen graph covered found]
    rfl
  | case2 _ _ _ covered _ missing visible =>
    rw [reifyFrom_fresh graph covered missing, visible]
    rfl
  | case3 _ _ _ covered _ missing direction peer first rest visible ih =>
    rw [reifyFrom_fresh graph covered missing, visible]
    exact Term.guarded_mu_branch (direction, peer) first.label first.sorts (ih first.next)
      (branchesOf_guarded _ ih rest)

theorem Graph.reify_guarded (state : graph.State) : (graph.reify state).guarded :=
  reifyFrom_guarded graph _ _ _ state

private theorem branchesOf_noEndBinder {State : Type} {depth : Nat}
    (resume : State → L depth) (guarded : ∀ state, (resume state).NoEndBinder)
    (alternatives : List (Alternative Label SortName State)) :
    (branchesOf resume alternatives).NoEndBinder := by
  induction alternatives with
  | nil => trivial
  | cons alternative rest ih =>
    exact ⟨guarded _, ih⟩

private theorem reifyFrom_noEndBinder {depth : Nat} (scope : Fin depth → graph.State)
    (remaining : List graph.State) (covered : Covered graph scope remaining) (state : graph.State) :
    (reifyFrom graph scope remaining covered state).NoEndBinder := by
  induction depth, scope, remaining, covered, state using reifyFrom.induct graph with
  | case1 _ _ _ covered _ _ found =>
    rw [reifyFrom_seen graph covered found]
    trivial
  | case2 _ _ _ covered _ missing visible =>
    rw [reifyFrom_fresh graph covered missing, visible]
    trivial
  | case3 _ _ _ covered _ missing direction peer first rest visible ih =>
    rw [reifyFrom_fresh graph covered missing, visible]
    exact ⟨by simp, ih first.next, branchesOf_noEndBinder _ ih rest⟩

theorem Graph.reify_noEndBinder (state : graph.State) : (graph.reify state).NoEndBinder :=
  reifyFrom_noEndBinder graph _ _ _ state

private theorem branchesOf_labels {State : Type} {depth : Nat} (resume : State → L depth)
    (alternatives : List (Alternative Label SortName State)) :
    (branchesOf resume alternatives).labels = alternatives.map Alternative.label := by
  induction alternatives with
  | nil => rfl
  | cons alt rest ih => simp [branchesOf, Branches.labels, ih]

private theorem branchesOf_distinct {State : Type} {depth : Nat} [DecidableEq Label]
    (resume : State → L depth) (distinct : ∀ state, (resume state).distinctLabels)
    (alternatives : List (Alternative Label SortName State)) : (branchesOf resume alternatives).distinctAlternatives := by
  induction alternatives with
  | nil => rfl
  | cons alt rest ih => exact Bool.and_eq_true_iff.mpr ⟨distinct alt.next, ih⟩

private theorem reifyFrom_distinct [DecidableEq Label] (form : graph.WellFormed)
    {depth : Nat} (scope : Fin depth → graph.State) (remaining : List graph.State)
    (covered : Covered graph scope remaining) (state : graph.State) :
    (reifyFrom graph scope remaining covered state).distinctLabels := by
  induction depth, scope, remaining, covered, state using reifyFrom.induct graph with
  | case1 _ _ _ covered _ _ found =>
    rw [reifyFrom_seen graph covered found]
    rfl
  | case2 _ _ _ covered _ missing visible =>
    rw [reifyFrom_fresh graph covered missing, visible]
    rfl
  | case3 depth scope remaining covered state missing direction peer first rest visible ih =>
    rw [reifyFrom_fresh graph covered missing, visible]
    have nodup := form state
    rw [visible] at nodup
    simp only [Head.alternatives, List.map_cons] at nodup
    simp [Term.distinctLabels, branchesOf_labels, nodup, ih,
      branchesOf_distinct _ ih rest]

/-- Reification preserves uniqueness of labels in every menu. -/
theorem Graph.reify_distinct [DecidableEq Label] (form : graph.WellFormed) (state : graph.State) :
    (graph.reify state).distinctLabels := reifyFrom_distinct graph form _ _ _ _

private theorem branchesOf_distinct_peers {n : Nat} {State : Type} {depth : Nat}
    (owner : Fin n) (resume : State → Local (Fin n) Label SortName depth)
    (valid : ∀ state, Global.peersDistinct owner (resume state))
    (alternatives : List (Alternative Label SortName State)) :
    Global.alternativesPeersDistinct owner (branchesOf resume alternatives) := by
  induction alternatives with
  | nil => trivial
  | cons alt rest ih => exact ⟨valid alt.next, ih⟩

private theorem reifyFrom_peersDistinct {n : Nat} (graph : Graph (Fin n) Label SortName) (owner : Fin n)
    (form : ∀ state direction peer first rest, graph.head state = .choice direction peer first rest → owner ≠ peer)
    {depth : Nat} (scope : Fin depth → graph.State) (remaining : List graph.State)
    (covered : Covered graph scope remaining) (state : graph.State) :
    Global.peersDistinct owner (reifyFrom graph scope remaining covered state) := by
  induction depth, scope, remaining, covered, state using reifyFrom.induct graph with
  | case1 _ _ _ covered _ _ found =>
    rw [reifyFrom_seen graph covered found]
    trivial
  | case2 _ _ _ covered _ missing visible =>
    rw [reifyFrom_fresh graph covered missing, visible]
    trivial
  | case3 depth scope remaining covered state missing direction peer first rest visible ih =>
    rw [reifyFrom_fresh graph covered missing, visible]
    exact ⟨form state direction peer first rest visible, ih first.next, branchesOf_distinct_peers owner _ ih rest⟩

/-- Reification preserves the distinctness of the addressed peers. -/
theorem Graph.reify_peersDistinct {n : Nat} (graph : Graph (Fin n) Label SortName) (owner : Fin n)
    (form : ∀ state direction peer first rest, graph.head state = .choice direction peer first rest → owner ≠ peer)
    (state : graph.State) : Global.peersDistinct owner (graph.reify state) :=
  reifyFrom_peersDistinct graph owner form _ _ _ _

/-- A reified subterm closed with representations of the binders in its scope. -/
private inductive Reified : L 0 → graph.State → Prop where
  | close {depth : Nat} {scope : Fin depth → graph.State} {remaining : List graph.State}
      {covered : Covered graph scope remaining} {sigma : Fin depth → L 0} {state : graph.State}
      (binders : ∀ index, Reified (sigma index) (scope index)) :
      Reified ((reifyFrom graph scope remaining covered state).substitute sigma) state

private theorem reified_reify (state : graph.State) : Reified graph (graph.reify state) state := by
  have closed : (graph.reify state).substitute (fun i : Fin 0 => i.elim0) = graph.reify state :=
    Term.substitute_closed _
  rw [← closed]
  exact .close (fun i => i.elim0)

private theorem Reified.exposes {type : L 0} {state : graph.State} (represents : Reified graph type state) :
    ∃ resume : graph.State → L 0, observes type ((graph.head state).map resume) ∧
      ∀ next, Reified graph (resume next) next := by
  induction represents with
  | @close depth scope remaining covered sigma state binders ih =>
    cases found : binderIndex graph scope state with
    | some index =>
      rw [reifyFrom_seen graph covered found, Term.substitute]
      simpa only [binderIndex_some graph found] using ih index
    | none =>
      cases visible : graph.head state with
      | «end» =>
        refine ⟨graph.reify, ?_, reified_reify graph⟩
        rw [reifyFrom_fresh graph covered found, visible, Term.substitute, Head.map]
        exact ⟨.end, .end, rfl⟩
      | choice direction peer first rest =>
        letI := graph.stateEq
        let children next := reifyFrom graph (Fin.cases state scope) (remaining.erase state)
          (covered.extend graph state) next
        let body := Term.branch (direction, peer) first.label first.sorts
          (children first.next) (branchesOf children rest)
        let closed := Term.mu (body.substitute (liftSubstitution sigma))
        let inside : Fin (depth + 1) → L 0 := Fin.cases closed sigma
        refine ⟨fun next => (children next).substitute inside, ?_, ?_⟩
        · rw [reifyFrom_fresh graph covered found, visible]
          change observes closed ((Head.choice direction peer first rest).map
            (fun next => (children next).substitute inside))
          refine ⟨body.substitute inside, ?_, ?_⟩
          · apply Exposes.unfold
            rw [Term.unfold_liftSubstitution]
            exact .branch
          · change some (Head.choice direction peer
                ⟨first.label, first.sorts, (children first.next).substitute inside⟩
                ((branchesOf children rest).substitute inside).alternatives) =
              some ((Head.choice direction peer first rest).map (fun next => (children next).substitute inside))
            rw [branchesOf_substitute]
            rfl
        · intro next
          apply Reified.close
          intro index
          refine Fin.cases ?_ (fun i => ?_) index
          · simp only [Fin.cases_zero]
            change Reified graph closed state
            have original := Reified.close (graph := graph) (remaining := remaining)
              (covered := covered) (state := state) binders
            rw [reifyFrom_fresh graph covered found, visible] at original
            exact original
          · simpa only [inside, Fin.cases_succ] using binders i

/-- The graph and the reified type expose the same head at every related
state, with each continuation related to its original graph target. -/
theorem Graph.reify_respects_heads (state : graph.State) :
    ∃ related : L 0 → graph.State → Prop, related (graph.reify state) state ∧
      ∀ {type state}, related type state →
        ∃ resume : graph.State → L 0, observes type ((graph.head state).map resume) ∧
          ∀ next, related (resume next) next :=
  ⟨Reified graph, reified_reify graph state, fun proof => proof.exposes graph⟩

private theorem includes_map {State Target : Type} (resume : State → Target)
    (alternatives : List (Alternative Label SortName State)) {related : State → Target → Prop}
    (next : ∀ state, related state (resume state)) :
    Includes related alternatives (alternatives.map (Alternative.map resume)) :=
  fun alternative present =>
    ⟨alternative.map resume, List.mem_map.mpr ⟨alternative, present, rfl⟩, rfl, rfl, next _⟩

private theorem includes_unmap {State Target : Type} (resume : State → Target)
    (alternatives : List (Alternative Label SortName State)) {related : State → Target → Prop}
    (next : ∀ state, related state (resume state)) :
    Includes (fun b a => related a b) (alternatives.map (Alternative.map resume)) alternatives := by
  intro mapped present
  obtain ⟨alternative, member, rfl⟩ := List.mem_map.mp present
  exact ⟨alternative, member, rfl, rfl, next _⟩

theorem Head.half_map {State Target : Type} (head : Head Role Label SortName State)
    (resume : State → Target) {related : State → Target → Prop} (next : ∀ s, related s (resume s)) :
    Head.Half related head (head.map resume) := by
  cases head with
  | «end» => exact .end
  | choice direction peer first rest =>
    cases direction
    · exact .send (includes_map resume (first :: rest) next) (includes_unmap resume (first :: rest) next)
    · exact .receive (includes_unmap resume (first :: rest) next)

theorem Head.map_half {State Target : Type} (head : Head Role Label SortName State)
    (resume : State → Target) {related : State → Target → Prop} (next : ∀ s, related s (resume s)) :
    Head.Half (fun b a => related a b) (head.map resume) head := by
  cases head with
  | «end» => exact .end
  | choice direction peer first rest =>
    cases direction
    · exact .send (includes_unmap resume (first :: rest) next) (includes_map resume (first :: rest) next)
    · exact .receive (includes_map resume (first :: rest) next)

/-- Reification gives the same observable behavior as the graph in both
directions, including direction, peer, labels and payload signatures. -/
theorem Graph.reify_bisimilar (state : graph.State) :
    Bisimilar observes graph.observe (graph.reify state) state := by
  refine ⟨Reified graph, reified_reify graph state, ?_⟩
  intro type state related
  obtain ⟨resume, exposed, next⟩ := related.exposes graph
  exact ⟨_, _, exposed, rfl, (graph.head state).map_half resume next, (graph.head state).half_map resume next⟩

theorem Graph.reify_half_equivalent (state : graph.State) :
    HalfSub graph.observe observes state (graph.reify state) ∧
    HalfSub observes graph.observe (graph.reify state) state :=
  let equivalent := graph.reify_bisimilar state
  ⟨equivalent.symm.half, equivalent.half⟩

end Mpst.Scoped.Local
