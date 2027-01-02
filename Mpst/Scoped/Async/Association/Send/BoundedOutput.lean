import Mpst.Scoped.Async.Association.Send.BoundedContext
import Mpst.Scoped.Async.Association.Projection.DeterministicMerge

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName A : Type}

local notation "T" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act
local notation "Alt" => Alternative Label SortName A

variable (subsort : SortName → SortName → Prop)
variable (peer : Role) (label : Label) (sorts : List SortName)

local notation "Wanted" => (Action.mk Direction.send peer label sorts : Act)

/-- A single-input pruning blocks matches whose tested prefix, including
the selected send, is within the given bound. -/
def BlocksOutputWithin (bound : Nat) (tree : T) : Prop :=
  ∀ {matched : Act} {skipped : List Act} {suffix : Linear}, skipped.length < bound →
    (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
    Follows Tree.observes tree (Path.prepend skipped (.cons matched suffix)) → False

variable {subsort peer label sorts}

private theorem blocks_at_send {observe : Observe Role Label SortName A} {state : A} {tree : T}
    {first : Alt} {rest : List Alt} {bound : Nat}
    (functional : observe.Functional) (seen : observe state (.choice .send peer first rest))
    (pruned : Prunes .receive observe state tree)
    (absent : ¬ OutputContextWithin subsort observe peer label sorts (bound + 1) state) :
    BlocksOutputWithin subsort peer label sorts (bound + 1) tree := by
  intro matched skipped suffix _ compared legal path
  obtain ⟨alt, member, tail, starts, _⟩ := (pruned.source_path path).choice_head functional seen
  cases skipped with
  | nil =>
    have same := (Path.cons_injective starts).1
    rw [same] at compared
    exact absent (.output seen member compared.2.2.1 compared.2.2.2)
  | cons first rest =>
    have same := (Path.cons_injective starts).1
    have crosses := legal first List.mem_cons_self
    rw [same] at crosses
    simp [Action.CanOvertake] at crosses

private theorem blocks_past_head {direction : Direction} {other : Role}
    {first : Alternative Label SortName T} {rest : List (Alternative Label SortName T)} {tree : T} {bound : Nat}
    (seen : Tree.observes tree (.choice direction other first rest))
    (different : direction = .send → peer ≠ other)
    (children : ∀ alt ∈ first :: rest, BlocksOutputWithin subsort peer label sorts bound alt.next) :
    BlocksOutputWithin subsort peer label sorts (bound + 1) tree := by
  intro matched skipped suffix short compared legal path
  obtain ⟨alt, member, tail, starts, follows⟩ := path.choice_head Tree.observes_functional seen
  cases skipped with
  | nil =>
    have same := (Path.cons_injective starts).1
    rw [same] at compared
    exact different compared.1.symm compared.2.1
  | cons first rest =>
    obtain ⟨_, rfl⟩ := Path.cons_injective starts
    exact children alt member (Nat.lt_of_succ_lt_succ short) compared
      (fun prior member => legal prior (List.mem_cons_of_mem _ member)) follows

/-- If there is no output context within the bound, one SI pruning
thwarts every legal path to the selected send within that bound. -/
theorem OutputContextWithin.blocking_pruning {observe : Observe Role Label SortName A} {valid : A → Prop}
    (functional : observe.Functional)
    (progress : ∀ state, valid state → ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {state : A} {bound : Nat} (invariant : valid state)
    (absent : ¬ OutputContextWithin subsort observe peer label sorts bound state) :
    ∃ tree, Prunes .receive observe state tree ∧ BlocksOutputWithin subsort peer label sorts bound tree := by
  classical
  induction bound generalizing state with
  | zero =>
    obtain ⟨tree, pruned⟩ := Prunes.exists_of_progress progress .receive invariant
    exact ⟨tree, pruned, fun short => (Nat.not_lt_zero _ short).elim⟩
  | succ bound ih =>
    obtain ⟨head, seen, validChildren⟩ := progress state invariant
    cases head with
    | «end» =>
      let head : Head Role Label SortName T := .end
      have displayed : Tree.observes (Tree.graft head) head := Tree.head_graft _
      refine ⟨Tree.graft head, (Prunes.eq_1 _ _ _ _).mpr ⟨.end, seen, displayed.symm ▸ Pruning.Rule.end⟩, ?_⟩
      intro matched skipped suffix _ _ _ path
      have ends := (Follows.end_head Tree.observes_functional displayed).mp path
      have starts := congrArg (fun path : Linear => path.atIndex 0) ends
      cases skipped <;> cases starts
    | choice direction other first rest =>
      cases direction with
      | receive =>
        obtain ⟨alt, present, fails⟩ : ∃ alt ∈ first :: rest,
            ¬ OutputContextWithin subsort observe peer label sorts bound alt.next := by
          apply Classical.byContradiction
          intro all
          exact absent (.input seen (fun alt present =>
            Classical.byContradiction (fun bad => all ⟨alt, present, bad⟩)))
        obtain ⟨child, prunes, blocked⟩ := ih (validChildren alt present) fails
        let head : Head Role Label SortName T := .choice .receive other ⟨alt.label, alt.sorts, child⟩ []
        have displayed : Tree.observes (Tree.graft head) head := Tree.head_graft _
        refine ⟨Tree.graft head, (Prunes.eq_1 _ _ _ _).mpr ⟨_, seen, displayed.symm ▸ Pruning.Rule.select ?_⟩,
          blocks_past_head displayed (fun different => nomatch different) ?_⟩
        · intro selected member
          obtain rfl := List.mem_singleton.mp member
          exact ⟨alt, present, rfl, rfl, prunes⟩
        · intro selected member
          obtain rfl := List.mem_singleton.mp member
          exact blocked
      | send =>
        by_cases same : peer = other
        · subst other
          obtain ⟨tree, pruned⟩ := Prunes.exists_of_progress progress .receive invariant
          exact ⟨tree, pruned, blocks_at_send functional seen pruned absent⟩
        · have witnesses (alt : Alt) (present : alt ∈ first :: rest) :
              ∃ child, Prunes .receive observe alt.next child ∧ BlocksOutputWithin subsort peer label sorts bound child :=
            ih (validChildren alt present) (fun found => absent (.otherOutput same seen present found))
          let child (alt : Alt) : T := if present : alt ∈ first :: rest then (witnesses alt present).choose else (Tree.graft .end)
          let update (alt : Alt) := alt.map (fun _ => child alt)
          have witness (alt : Alt) (present : alt ∈ first :: rest) :
              Prunes .receive observe alt.next (child alt) ∧ BlocksOutputWithin subsort peer label sorts bound (child alt) := by
            simpa only [child, dite_eq_left present] using (witnesses alt present).choose_spec
          let head := Head.choice .send other (update first) (rest.map update)
          have displayed : Tree.observes (Tree.graft head) head := Tree.head_graft _
          refine ⟨Tree.graft head, (Prunes.eq_1 _ _ _ _).mpr ⟨_, seen, displayed.symm ▸ Pruning.Rule.retain (by decide) ?_⟩,
            blocks_past_head displayed (fun _ => same) ?_⟩
          · exact Pruning.Menu.map_children child _ (fun alt present => (witness alt present).1)
          · intro selected member
            change selected ∈ (first :: rest).map update at member
            obtain ⟨alt, present, rfl⟩ := List.mem_map.mp member
            exact (witness alt present).2

variable [DecidableEq Label]

/-- A branch can be discarded when the remaining height cannot reach the
selected send under every single-input pruning. -/
def NoOutputWithinRemaining (subsort : SortName → SortName → Prop) (peer : Role) (label : Label)
    (sorts : List SortName) (height : Nat) (history : List Act) (state : T) : Prop :=
  ¬ OutputContextWithin subsort Tree.observes peer label sorts (height - history.length) state

private theorem choose_children {menu : List (Alternative Label SortName T)}
    {satisfies : Alternative Label SortName T → T → Prop}
    (witnesses : ∀ alt ∈ menu, ∃ next, satisfies alt next) :
    ∃ next : Alternative Label SortName T → T, ∀ alt ∈ menu, satisfies alt (next alt) := by
  classical
  let next (alt : Alternative Label SortName T) := if present : alt ∈ menu then (witnesses alt present).choose else alt.next
  refine ⟨next, fun alt present => ?_⟩
  simpa only [next, dite_eq_left present] using (witnesses alt present).choose_spec

omit [DecidableEq Label] in
private theorem graft_updated_distinct {direction : Direction} {other : Role}
    {first : Alternative Label SortName T} {rest : List (Alternative Label SortName T)}
    {next : Alternative Label SortName T → T}
    (labels : ((first :: rest).map Alternative.label).Nodup)
    (valid : ∀ alt ∈ first :: rest, (next alt).DistinctLabels) :
    (Tree.graft (.choice direction other (first.map (fun _ => next first))
      (rest.map fun alt => alt.map (fun _ => next alt)))).DistinctLabels := by
  refine Tree.DistinctLabels.of_head (Tree.head_graft _) ?_ ?_
  · simpa [Head.alternatives, List.map_map, Alternative.map, Function.comp_def] using labels
  · intro updated present
    change updated ∈ (first :: rest).map (fun alt => alt.map (fun _ => next alt)) at present
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
    exact valid original member

/-- Cut a deterministic output context at a fixed height. At earlier
outputs keep every branch that can supply the action within the remaining
height. Every discarded branch has a bounded rejection witness. -/
theorem OutputContextWithin.cancellation {state : T} {bound height : Nat} {history : List Act}
    (context : OutputContextWithin subsort Tree.observes peer label sorts bound state)
    (remaining : height = bound + history.length) (valid : state.DistinctLabels) :
    ∃ updated, SendContextWithin subsort Tree.observes peer label sorts
        (NoOutputWithinRemaining subsort peer label sorts height) bound history state updated ∧
      updated.DistinctLabels := by
  classical
  induction bound generalizing history state with
  | zero => cases context
  | succ bound ih =>
    cases context with
    | output seen offered sameLabel payload =>
      have distinct := valid.heads seen
      exact ⟨_, .send seen distinct.1 offered sameLabel.symm payload, distinct.2 _ offered⟩
    | @input _ sender _ first rest seen earlier =>
      have distinct := valid.heads seen
      obtain ⟨next, children⟩ := choose_children (menu := first :: rest) (fun alt present =>
        ih (earlier alt present) (history := history ++ [⟨.receive, sender, alt.label, alt.sorts⟩])
          (by simp only [List.length_append, List.length_singleton]; omega) (distinct.2 alt present))
      let shown := Head.choice .receive sender (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))
      exact ⟨Tree.graft shown, .earlierInput next seen (Tree.head_graft _) (fun alt present => (children alt present).1),
        graft_updated_distinct distinct.1 (fun alt present => (children alt present).2)⟩
    | @otherOutput recipient _ _ first selected rest different seen offered available =>
      have distinct := valid.heads seen
      let keep (alt : Alternative Label SortName T) := decide (OutputContextWithin subsort Tree.observes peer label sorts bound alt.next)
      let kept := (first :: rest).filter keep
      have validKept : (kept.map Alternative.label).Nodup :=
        ((List.filter_sublist (p := keep) (l := first :: rest)).map Alternative.label).nodup distinct.1
      have witnesses (alt : Alternative Label SortName T) (present : alt ∈ kept) :
          ∃ updated, SendContextWithin subsort Tree.observes peer label sorts
            (NoOutputWithinRemaining subsort peer label sorts height) bound
            (history ++ [⟨.send, recipient, alt.label, alt.sorts⟩]) alt.next updated ∧ updated.DistinctLabels := by
        obtain ⟨offered, within⟩ := List.mem_filter.mp present
        exact ih (of_decide_eq_true within) (by simp only [List.length_append, List.length_singleton]; omega)
          (distinct.2 alt offered)
      obtain ⟨next, children⟩ := choose_children witnesses
      cases nonempty : kept with
      | nil =>
        have present : selected ∈ kept := List.mem_filter.mpr ⟨offered, decide_eq_true available⟩
        rw [nonempty] at present
        cases present
      | cons keptFirst keptRest =>
        let shown := Head.choice .send recipient (keptFirst.map (fun _ => next keptFirst))
          (keptRest.map fun alt => alt.map (fun _ => next alt))
        refine ⟨Tree.graft shown, .earlierOutput next different seen (Tree.head_graft _) ?_ ?_ ?_,
          graft_updated_distinct (nonempty ▸ validKept) (fun alt present => (children alt (nonempty.symm ▸ present)).2)⟩
        · intro alt present
          exact (List.mem_filter.mp (nonempty.symm ▸ present)).1
        · intro alt present
          exact (children alt (nonempty.symm ▸ present)).1
        · intro alt available dropped hasContext
          have consumed : height - (history ++ [(⟨.send, recipient, alt.label, alt.sorts⟩ : Act)]).length = bound := by
            simp only [List.length_append, List.length_singleton]
            omega
          change OutputContextWithin subsort Tree.observes peer label sorts
            (height - (history ++ [(⟨.send, recipient, alt.label, alt.sorts⟩ : Act)]).length) alt.next at hasContext
          rw [consumed] at hasContext
          exact dropped (nonempty ▸ List.mem_filter.mpr ⟨available, decide_eq_true hasContext⟩)

/-- A common bound on selected-output matches yields one finite
cancellation and a subtype proof for the remaining endpoint. -/
theorem cancellation_of_bounded_matches {Left : Type} {left : Observe Role Label SortName Left}
    {next : Left} {source : T} {height : Nat}
    (valid : source.DistinctLabels)
    (prunable : ∃ tree, Prunes .send left next tree)
    (bounded : ∀ leftTree, Prunes .send left next leftTree → ∀ rightTree, Prunes .receive Tree.observes source rightTree →
      SelectedOutputMatch subsort peer label sorts (· < height) leftTree rightTree) :
    ∃ updated, SendContextWithin subsort Tree.observes peer label sorts
        (NoOutputWithinRemaining subsort peer label sorts height) height [] source updated ∧
      updated.DistinctLabels ∧ AsyncSubSubsort subsort left Tree.observes next updated := by
  have progress (tree : T) (_ : True) : ∃ head, Tree.observes tree head ∧ ∀ alt ∈ head.alternatives, True :=
    ⟨tree.head, rfl, fun _ _ => trivial⟩
  have finite : OutputContextWithin subsort Tree.observes peer label sorts height source := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨root, prunes, rejects⟩ := OutputContextWithin.blocking_pruning Tree.observes_functional progress trivial absent
    obtain ⟨leftTree, leftPrunes⟩ := prunable
    obtain ⟨_, _, _, _, within, compared, legal, follows, _, _⟩ := bounded leftTree leftPrunes root prunes
    exact rejects within compared legal follows
  obtain ⟨updated, cut, updatedValid⟩ := finite.cancellation (height := height) (history := []) (by simp) valid
  refine ⟨updated, cut, updatedValid, ?_⟩
  apply cut.unbounded.residual_subtype_when subsort Tree.observes peer label sorts Tree.observes_functional
    progress bounded (validSource := trivial)
  intro leftTree _ history state absent _
  obtain ⟨root, prunes, rejects⟩ := OutputContextWithin.blocking_pruning Tree.observes_functional progress trivial absent
  refine ⟨root, prunes, ?_⟩
  intro matched skipped tail leftPath within compared legal walk _ _
  exact rejects (by change history.length + skipped.length < height at within; omega) compared legal walk

end Mpst.Scoped.Local.Async
