import Mpst.Scoped.Async.Association.Projection.DeterministicMerge
import Mpst.Scoped.Async.Association.Inversion
import Mpst.Scoped.Async.Pruning.Avoiding
import Mpst.Scoped.Async.Subtyping.RefinementReplay

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName State : Type}

local notation "T" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Erased" => Action Role Label Unit

/-- A pruning preserves label determinism supplied by an observation
invariant on the source. -/
theorem Prunes.distinct_labels_of {observe : Observe Role Label SortName State}
    {resolve : Direction} {valid : State → Prop} {source : State} {tree : T}
    (pruned : Prunes resolve observe source tree) (invariant : valid source)
    (deterministic : ∀ {state head}, valid state → observe state head →
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next) :
    tree.DistinctLabels := by
  let good (tree : T) := ∃ state, valid state ∧ Prunes resolve observe state tree
  apply Tree.DistinctLabels.coinduct good ?_ tree ⟨source, invariant, pruned⟩
  rintro current ⟨state, allowed, pruned⟩
  obtain ⟨sourceHead, seen, rule⟩ := pruned.heads
  obtain ⟨unique, children⟩ := deterministic allowed seen
  refine ⟨rule.unique unique, ?_⟩
  intro alt belongs
  cases visible : current.head with
  | «end» =>
    rw [visible] at belongs
    cases belongs
  | choice direction peer first rest =>
    have step : Head.Step direction peer alt.label alt.sorts current.head alt.next := by
      rw [visible] at belongs ⊢
      cases alt
      exact .choose belongs
    obtain ⟨next, sourceStep, pruning⟩ := rule.back_step step
    cases sourceStep with
    | choose member => exact ⟨next, children _ member, pruning⟩

private theorem Tree.AgreesThrough.choice_heads {first second : T} {depth : Nat}
    {direction : Direction} {peer : Role} {head : Alternative Label SortName T}
    {rest : List (Alternative Label SortName T)}
    (agrees : first.AgreesThrough (depth + 1) second)
    (visible : Tree.observes first (.choice direction peer head rest)) :
    ∃ other tail, Tree.observes second (.choice direction peer other tail) ∧
      Pruning.Menu (Tree.AgreesThrough depth) (head :: rest) (other :: tail) := by
  change first.head = _ at visible
  cases seen : second.head with
  | «end» => simp [Tree.AgreesThrough, Tree.MatchesThrough, visible, seen] at agrees
  | choice otherDirection otherPeer other tail =>
    simp only [Tree.AgreesThrough, Tree.MatchesThrough, visible, seen] at agrees
    obtain ⟨rfl, rfl, paired⟩ := agrees
    exact ⟨other, tail, seen, paired⟩

private theorem Prunes.choice_agrees {observe : Observe Role Label SortName State}
    {resolve direction : Direction} {source : State} {second : T} {depth : Nat} {peer : Role}
    {firstHead secondHead a b : Alternative Label SortName T}
    {firstRest secondRest : List (Alternative Label SortName T)}
    (pruned : Prunes resolve observe source second)
    (shown : Tree.observes second (.choice direction peer secondHead secondRest))
    (menu : Pruning.Menu (Tree.AgreesThrough depth) (firstHead :: firstRest) (secondHead :: secondRest))
    (inFirst : a ∈ firstHead :: firstRest) (inSecond : b ∈ secondHead :: secondRest)
    (fixed : direction = resolve) : a.label = b.label := by
  subst direction
  have move : ObservedStep Tree.observes resolve peer b.label b.sorts second b.next := by
    refine ⟨_, shown, ?_⟩
    cases b
    exact .choose inSecond
  have singleton := pruned.forced_choice move
  have same := Tree.observes_functional shown singleton
  cases same
  obtain ⟨corresponding, member, label, _, _⟩ := menu.forward a inFirst
  obtain same := List.mem_singleton.mp member
  cases same
  exact label

/-- Bounded agreement of two pruned trees fixes their choices in the pruned
direction. After any common prefix of erased actions below that depth,
the paths can differ only at a retained choice. -/
theorem Prunes.controlled_of_agreesThrough {observe : Observe Role Label SortName State}
    {resolve choices : Direction} {source : State} {first second : T} {depth : Nat}
    {p q : Path Act} (opposite : choices ≠ resolve)
    (pruned : Prunes resolve observe source second) (distinct : first.DistinctLabels)
    (agrees : first.AgreesThrough depth second)
    (followsFirst : Follows Tree.observes first p) (followsSecond : Follows Tree.observes second q) :
    (p.map Action.erasePayloads).ControlledPrefix (q.map Action.erasePayloads) depth choices := by
  intro common
  induction common generalizing first second source p q depth with
  | nil =>
    intro action firstTail secondRest short pShape qShape
    cases depth with
    | zero => simp at short
    | succ depth =>
      cases seen : first.head with
      | «end» =>
        obtain rfl := (Follows.end_head Tree.observes_functional seen).mp followsFirst
        cases congrArg (fun path : Path Erased => path.atIndex 0) pShape
      | choice direction peer head rest =>
        obtain ⟨other, tail, shown, menu⟩ := agrees.choice_heads seen
        obtain ⟨a, inFirst, pTail, rfl, _⟩ := followsFirst.choice_head Tree.observes_functional seen
        obtain ⟨b, inSecond, qTail, rfl, _⟩ := followsSecond.choice_head Tree.observes_functional shown
        rw [Path.map_cons, Path.prepend_nil] at pShape qShape
        have same := (Path.cons_injective pShape).1
        subst action
        refine ⟨(⟨direction, peer, b.label, b.sorts⟩ : Act).erasePayloads, qTail.map Action.erasePayloads, qShape.symm, ?_⟩
        by_cases fixed : direction = resolve
        · have label := pruned.choice_agrees shown menu inFirst inSecond fixed
          exact .inl (by simp [Action.erasePayloads, label])
        · have otherSide : direction = choices := by
            cases direction <;> cases choices <;> cases resolve <;> simp_all
          exact .inr ⟨peer, ⟨otherSide, rfl⟩, ⟨otherSide, rfl⟩⟩
  | cons earlier common ih =>
    intro action firstTail secondRest short pShape qShape
    cases depth with
    | zero => simp at short
    | succ depth =>
      cases seen : first.head with
      | «end» =>
        obtain rfl := (Follows.end_head Tree.observes_functional seen).mp followsFirst
        cases congrArg (fun path : Path Erased => path.atIndex 0) pShape
      | choice direction peer head rest =>
        obtain ⟨other, tail, shown, menu⟩ := agrees.choice_heads seen
        obtain ⟨a, inFirst, pTail, rfl, pFollows⟩ := followsFirst.choice_head Tree.observes_functional seen
        obtain ⟨b, inSecond, qTail, rfl, qFollows⟩ := followsSecond.choice_head Tree.observes_functional shown
        rw [Path.map_cons, Path.prepend_cons] at pShape qShape
        obtain ⟨firstAction, pShape⟩ := Path.cons_injective pShape
        obtain ⟨secondAction, qShape⟩ := Path.cons_injective qShape
        have labels : a.label = b.label := congrArg Action.label (firstAction.trans secondAction.symm)
        obtain ⟨ancestor, present, sameLabel, _, children⟩ := menu.backward b inSecond
        have valid := distinct.heads seen
        have same := Alternative.eq_of_label valid.1 inFirst present (labels.trans sameLabel)
        subst ancestor
        have moves : ObservedStep Tree.observes direction peer b.label b.sorts second b.next := by
          refine ⟨_, shown, ?_⟩
          cases b
          exact .choose inSecond
        obtain ⟨nextSource, _, nextPrunes⟩ := pruned.back_step moves
        exact ih nextPrunes (valid.2 _ inFirst) children pFollows qFollows
          (Nat.lt_of_succ_lt_succ short) pShape qShape

end Mpst.Scoped.Local.Async
