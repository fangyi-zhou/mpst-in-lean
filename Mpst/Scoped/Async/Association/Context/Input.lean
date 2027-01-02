import Mpst.Scoped.Async.Association.Inversion
import Mpst.Scoped.Async.Pruning.Schedule

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "Alt" => Alternative Label SortName B
local notation "Menu" => Head Role Label SortName B
local notation "BranchTree" => Tree Role Label SortName

variable (right : Observe Role Label SortName B) (peer : Role) (accepts : Label → List SortName → Prop)

/-- A finite input context ending at a receive from the given peer. Every
earlier input branch has such a context and every terminal offer is accepted. -/
inductive InputContext : B → Prop where
  | target {first : Alt} {rest : List Alt} :
      right state (.choice .receive peer first rest) →
      (∀ alt ∈ first :: rest, accepts alt.label alt.sorts) → InputContext state
  | earlier {other : Role} {first : Alt} {rest : List Alt} :
      other ≠ peer → right state (.choice .receive other first rest) →
      (∀ alt ∈ first :: rest, InputContext alt.next) → InputContext state

theorem InputContext.excludes_send (functional : right.Functional)
    {state : B} {other : Role} {first : Alt} {rest : List Alt}
    (context : InputContext right peer accepts state)
    (sees : right state (.choice .send other first rest)) : False := by
  cases context with
  | target observed _ | earlier _ observed _ => cases functional sees observed

theorem InputContext.accepts_at_peer (functional : right.Functional)
    {state : B} {first : Alt} {rest : List Alt} {alt : Alt}
    (context : InputContext right peer accepts state)
    (sees : right state (.choice .receive peer first rest)) (present : alt ∈ first :: rest) :
    accepts alt.label alt.sorts := by
  cases context with
  | target observed accepted =>
    cases functional sees observed
    exact accepted alt present
  | earlier different observed _ =>
    cases functional sees observed
    exact (different rfl).elim

theorem InputContext.descend (functional : right.Functional)
    {state : B} {other : Role} {first : Alt} {rest : List Alt} {alt : Alt}
    (context : InputContext right peer accepts state) (different : other ≠ peer)
    (sees : right state (.choice .receive other first rest)) (present : alt ∈ first :: rest) :
    InputContext right peer accepts alt.next := by
  cases context with
  | target observed _ =>
    cases functional sees observed
    exact (different rfl).elim
  | earlier _ observed children =>
    cases functional sees observed
    exact children alt present

private structure InputSearch (valid : B → Prop) where
  state : B
  searching : Bool
  hasHead : valid state
  fails : searching = true → ¬ InputContext right peer accepts state

private abbrev IsEarlier (action : Act) : Prop := action.direction = .receive ∧ action.peer ≠ peer
private abbrev IsTarget (action : Act) : Prop := action.direction = .receive ∧ action.peer = peer

/-- A search outside the context chooses a bad offer at the target peer
or descends into a failing branch at another peer. -/
private theorem input_search_head {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (seed : InputSearch right peer accepts valid) :
    ∃ (original : Menu) (chosen : Head Role Label SortName (InputSearch right peer accepts valid)),
      right seed.state original ∧
      Pruning.Rule .receive (fun source next => source = next.state) original chosen ∧
      ∀ action next, Head.Step action.direction action.peer action.label action.sorts chosen next →
        seed.searching = true →
        (IsEarlier peer action → next.searching = true) ∧
        (IsTarget peer action → ¬ accepts action.label action.sorts) := by
  classical
  obtain ⟨head, exposed, children⟩ := progress seed.state seed.hasHead
  cases head with
  | «end» => exact ⟨.end, .end, exposed, .end, fun _ _ moved => nomatch moved⟩
  | choice direction other first rest =>
    cases direction with
    | send =>
      let child (alt : Alt) : InputSearch right peer accepts valid :=
        if present : alt ∈ first :: rest then
          ⟨alt.next, false, children alt present, by simp⟩
        else seed
      let map (alt : Alt) := alt.map (fun _ => child alt)
      refine ⟨_, .choice .send other (map first) (rest.map map), exposed,
        .retain (by decide) (Pruning.Menu.map_children child _ ?_), ?_⟩
      · intro alt present
        simp only [child, dite_eq_left present]
      · intro action next moved _
        have direction := moved.in_choice.1
        constructor
        · intro earlier
          cases direction.symm.trans earlier.1
        · intro target
          cases direction.symm.trans target.1
    | receive =>
      have bad : ∃ alt ∈ first :: rest, seed.searching = true →
          (other = peer → ¬ accepts alt.label alt.sorts) ∧
          (other ≠ peer → ¬ InputContext right peer accepts alt.next) := by
        by_cases active : seed.searching = true
        · by_cases same : other = peer
          · subst other
            apply Classical.byContradiction
            intro unavailable
            apply seed.fails active
            apply InputContext.target exposed
            intro alt offered
            exact Classical.byContradiction (fun rejected =>
              unavailable ⟨alt, offered, fun _ => ⟨fun _ => rejected, fun different => (different rfl).elim⟩⟩)
          · apply Classical.byContradiction
            intro unavailable
            apply seed.fails active
            apply InputContext.earlier same exposed
            intro alt offered
            exact Classical.byContradiction (fun outside =>
              unavailable ⟨alt, offered, fun _ => ⟨fun equal => (same equal).elim, fun _ => outside⟩⟩)
        · exact ⟨first, List.mem_cons_self, fun impossible => (active impossible).elim⟩
      obtain ⟨alt, present, fails⟩ := bad
      let next : InputSearch right peer accepts valid :=
        ⟨alt.next, seed.searching && decide (other ≠ peer), children alt present,
          fun active => (fails (Bool.and_eq_true_iff.mp active).1).2 (of_decide_eq_true (Bool.and_eq_true_iff.mp active).2)⟩
      let picked := alt.map (fun _ => next)
      refine ⟨_, .choice .receive other picked [], exposed, .select ?_, ?_⟩
      · intro branch member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨alt, present, rfl, rfl, rfl⟩
      · intro action after moved active
        obtain ⟨_, samePeer, member⟩ := moved.in_choice
        obtain ⟨sameLabel, samePayload, sameNext⟩ := Alternative.mk.inj (List.mem_singleton.mp member)
        constructor
        · intro earlier
          have otherPeer : other ≠ peer := samePeer ▸ earlier.2
          rw [sameNext]
          exact Bool.and_eq_true_iff.mpr ⟨active, decide_eq_true otherPeer⟩
        · intro target
          rw [sameLabel, samePayload]
          exact (fails active).1 (samePeer.symm.trans target.2)

/-- If every SI pruning can reach an accepted input from the given peer,
crossing only inputs from other peers, then those inputs form a finite
context. Otherwise a single avoiding pruning defeats every witness path. -/
theorem InputContext.of_prunings {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {state : B} (validState : valid state)
    (matchPruning : ∀ tree, Prunes .receive right state tree →
      ∃ (skipped : List Act) (target : Act) (cut : BranchTree),
        (∀ action ∈ skipped, IsEarlier peer action) ∧ IsTarget peer target ∧
        accepts target.label target.sorts ∧ FollowTrace Tree.observes (skipped ++ [target]) tree cut) :
    InputContext right peer accepts state := by
  classical
  apply Classical.byContradiction
  intro absent
  let Seed := InputSearch right peer accepts valid
  let heads (seed : Seed) := (input_search_head right peer accepts progress seed).choose_spec.choose
  have headSpec (seed : Seed) :
      ∃ original, right seed.state original ∧
        Pruning.Rule .receive (fun source next => source = next.state) original (heads seed) ∧
        ∀ action next, Head.Step action.direction action.peer action.label action.sorts (heads seed) next →
          seed.searching = true →
          (IsEarlier peer action → next.searching = true) ∧
          (IsTarget peer action → ¬ accepts action.label action.sorts) :=
    ⟨_, (input_search_head right peer accepts progress seed).choose_spec.choose_spec⟩
  let start : Seed := ⟨state, true, validState, fun _ => absent⟩
  have pruned : Prunes .receive right state (Tree.ofHeads heads start) := by
    refine Prunes.of_coalgebra (source := right) (a := state) (b := start) .receive heads (fun original seed => original = seed.state) ?_ rfl
    rintro _ seed rfl
    obtain ⟨_, exposed, rule, _⟩ := headSpec seed
    exact ⟨_, exposed, rule⟩
  obtain ⟨skipped, target, cut, earlier, atTarget, accepted, steps⟩ := matchPruning _ pruned
  have impossible {skipped : List Act} {seed : Seed}
      (steps : FollowTrace Tree.observes (skipped ++ [target]) (Tree.ofHeads heads seed) cut)
      (active : seed.searching = true) (earlier : ∀ action ∈ skipped, IsEarlier peer action) : False := by
    induction skipped generalizing seed with
    | nil =>
      cases steps with
      | cons moved _ =>
        obtain ⟨next, moved, _⟩ := Tree.step_from_unfolding moved
        exact ((headSpec seed).choose_spec.2.2 target next moved active).2 atTarget accepted
    | cons action rest ih =>
      cases steps with
      | cons moved steps =>
        obtain ⟨next, taken, rfl⟩ := Tree.step_from_unfolding moved
        exact ih steps (((headSpec seed).choose_spec.2.2 action next taken active).1
          (earlier action List.mem_cons_self)) (fun act present => earlier act (List.mem_cons_of_mem _ present))
  exact impossible steps rfl earlier

/-- All inputs permitted by the reference at the end of the context have
a matching branch in the subtype, with contravariant payloads. -/
theorem InputContext.of_subtype_receive
    {subsort : SortName → SortName → Prop} {left : Observe Role Label SortName A}
    (functional : left.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source : A} {reference : B} {first : Alternative Label SortName A}
    {rest : List (Alternative Label SortName A)} {leftTree : BranchTree}
    (typed : AsyncSubSubsort subsort left right source reference)
    (receives : left source (.choice .receive peer first rest))
    (prunedLeft : Prunes .send left source leftTree) (validReference : valid reference) :
    InputContext right peer (fun label sorts => ∃ alt ∈ first :: rest,
      label = alt.label ∧ PayloadSubsort subsort sorts alt.sorts) reference := by
  apply InputContext.of_prunings right peer _ progress validReference
  intro tree pruned
  obtain ⟨chosen, target, skipped, _, _, _, _, cut, member, compared, earlier, _, _, _, _, _, _, walked⟩ :=
    typed.invert_receive subsort functional receives prunedLeft pruned
  exact ⟨skipped, target, cut, fun action present => ⟨(earlier action present).1, (earlier action present).2.symm⟩,
    ⟨compared.1.symm, compared.2.1.symm⟩, ⟨chosen, member, compared.2.2.1.symm, compared.2.2.2⟩, walked⟩

/-- A half supertype preserves the input context, possibly removing some
of its input alternatives. -/
theorem InputContext.of_halfSupertype
    {compare : Observe Role Label SortName A} (functional : right.Functional)
    {original : B} {state : A} (context : InputContext right peer accepts original)
    (below : HalfSub right compare original state) : InputContext compare peer accepts state := by
  induction context generalizing state with
  | target exposed offered =>
    obtain ⟨_, _, seen, seenOther, half⟩ := below.heads
    rw [functional seen exposed] at half
    cases half with
    | receive covers =>
      apply InputContext.target seenOther
      intro alt present
      obtain ⟨other, member, sameLabel, sameSorts, _⟩ := covers alt present
      exact sameLabel.symm ▸ sameSorts.symm ▸ offered other member
  | earlier different exposed _ ih =>
    obtain ⟨_, _, seen, seenOther, half⟩ := below.heads
    rw [functional seen exposed] at half
    cases half with
    | receive covers =>
      apply InputContext.earlier different seenOther
      intro alt present
      obtain ⟨other, member, _, _, lower⟩ := covers alt present
      exact ih other member lower

end Mpst.Scoped.Local.Async
