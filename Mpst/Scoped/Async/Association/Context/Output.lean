import Mpst.Scoped.Async.Association.Inversion
import Mpst.Scoped.Async.Pruning.Schedule

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "Menu" => Head Role Label SortName A
local notation "Alt" => Alternative Label SortName A

variable (subsort : SortName → SortName → Prop)
variable (observe : Observe Role Label SortName A)
variable (peer : Role) (label : Label) (sorts : List SortName)

/-- A finite context in which the selected send can occur. Hidden input
choices keep every alternative. Earlier sends to another peer may retain
a nonempty subset, witnessed here by one alternative with a context. -/
inductive OutputContext : A → Prop where
  | output {first selected : Alt} {rest : List Alt} :
      observe state (.choice .send peer first rest) →
      selected ∈ first :: rest → label = selected.label →
      PayloadSubsort subsort sorts selected.sorts → OutputContext state
  | input {first : Alt} {rest : List Alt} :
      observe state (.choice .receive sender first rest) →
      (∀ alt ∈ first :: rest, OutputContext alt.next) → OutputContext state
  | otherOutput {first selected : Alt} {rest : List Alt} :
      peer ≠ recipient → observe state (.choice .send recipient first rest) →
      selected ∈ first :: rest → OutputContext selected.next → OutputContext state

local notation "Wanted" => (Action.mk Direction.send peer label sorts : Act)

private theorem OutputContext.of_match {action : Act} {state after : A}
    (compared : (Wanted).Subsort subsort action)
    (moved : ObservedStep observe action.direction action.peer action.label action.sorts state after) :
    OutputContext subsort observe peer label sorts state := by
  rcases action with ⟨direction, recipient, name, payload⟩
  obtain ⟨hd, hp, hl, sortsCompared⟩ := compared
  change Direction.send = direction at hd
  change peer = recipient at hp
  change label = name at hl
  subst direction
  subst recipient
  obtain ⟨_, seen, step⟩ := moved
  cases step with
  | choose member => exact .output seen member hl sortsCompared

/-- Every single-input pruning retains a finite path to the output
requested by a finite output context. -/
theorem OutputContext.matches_pruning {state : A} {tree : Tree Role Label SortName}
    (context : OutputContext subsort observe peer label sorts state) (functional : observe.Functional)
    (pruned : Prunes .receive observe state tree) :
    ∃ (matched : Act) (skipped : List Act) (after : Tree Role Label SortName),
      (Wanted).Subsort subsort matched ∧ (∀ earlier ∈ skipped, (Wanted).CanOvertake earlier) ∧
      FollowTrace Tree.observes (skipped ++ [matched]) tree after := by
  induction context generalizing tree with
  | @output _ _ selected _ seen offered labelMatches payload =>
    have original : ObservedStep observe .send peer _ _ _ _ := ⟨_, seen, .choose offered⟩
    obtain ⟨cut, moved, _⟩ := pruned.retained_step functional (by decide) original
    exact ⟨⟨.send, peer, selected.label, selected.sorts⟩, [], cut, ⟨rfl, rfl, labelMatches, payload⟩, by simp, .cons moved .empty⟩
  | input seen _ children =>
    obtain ⟨alt, member, child, moved, subtree⟩ := Prunes.selected_action functional seen pruned
    obtain ⟨matched, skipped, after, compare, legal, run⟩ := children alt member subtree
    refine ⟨matched, ⟨.receive, _, alt.label, alt.sorts⟩ :: skipped, after, compare, ?_, .cons moved run⟩
    intro earlier member
    rcases List.mem_cons.mp member with rfl | later
    · exact .inl rfl
    · exact legal earlier later
  | otherOutput different seen offered _ child =>
    have original : ObservedStep observe .send _ _ _ _ _ := ⟨_, seen, .choose offered⟩
    obtain ⟨cut, moved, subtree⟩ := pruned.retained_step functional (by decide) original
    obtain ⟨matched, skipped, after, compared, legal, run⟩ := child subtree
    refine ⟨matched, ⟨.send, _, _, _⟩ :: skipped, after, compared, ?_, .cons moved run⟩
    intro earlier member
    rcases List.mem_cons.mp member with rfl | later
    · exact .inr different
    · exact legal earlier later

private structure SearchState (valid : A → Prop) where
  source : A
  searching : Bool
  hasHead : valid source
  failure : searching = true → ¬ OutputContext subsort observe peer label sorts source

/-- The choices of one step of a strategy that avoids the requested
output. It chooses one failing input and retains all outputs. After a
non-overtakable output, the rest of the pruning can choose freely. -/
private theorem search_head {valid : A → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (state : SearchState subsort observe peer label sorts valid) :
    ∃ (original : Menu) (chosen : Head Role Label SortName (SearchState subsort observe peer label sorts valid)),
      observe state.source original ∧
      Pruning.Rule .receive (fun original next => original = next.source) original chosen ∧
      ∀ (action : Act) next, Head.Step action.direction action.peer action.label action.sorts chosen next →
        state.searching = true → (Wanted).CanOvertake action → next.searching = true := by
  classical
  obtain ⟨head, seen, children⟩ := progress state.source state.hasHead
  cases head with
  | «end» => exact ⟨.end, .end, seen, .end, fun _ _ moved => nomatch moved⟩
  | choice direction other first rest =>
    cases direction with
    | receive =>
      have failing : ∃ alt ∈ first :: rest, state.searching = true →
          ¬ OutputContext subsort observe peer label sorts alt.next := by
        by_cases active : state.searching = true
        · by_cases existsFailure : ∃ alt ∈ first :: rest,
              ¬ OutputContext subsort observe peer label sorts alt.next
          · obtain ⟨alt, present, invalid⟩ := existsFailure
            exact ⟨alt, present, fun _ => invalid⟩
          · exfalso
            apply state.failure active
            exact .input seen (fun alt present =>
              Classical.byContradiction (fun bad => existsFailure ⟨alt, present, bad⟩))
        · exact ⟨first, List.mem_cons_self, fun impossible => (active impossible).elim⟩
      obtain ⟨alt, present, invalid⟩ := failing
      let next : SearchState subsort observe peer label sorts valid :=
        ⟨alt.next, state.searching, children alt present, invalid⟩
      let picked := alt.map (fun _ => next)
      refine ⟨.choice .receive other first rest, .choice .receive other picked [], seen, .select ?_, ?_⟩
      · intro branch member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨alt, present, rfl, rfl, rfl⟩
      · intro action after moved active _
        have member := (moved.in_choice).2.2
        have same : after = next := congrArg Alternative.next (List.mem_singleton.mp member)
        rw [same]
        exact active
    | send =>
      let child (alt : Alt) : SearchState subsort observe peer label sorts valid :=
        if present : alt ∈ first :: rest then
          ⟨alt.next, state.searching && decide (peer ≠ other), children alt present, fun active context =>
            let both := Bool.and_eq_true_iff.mp active
            state.failure both.1 (.otherOutput (of_decide_eq_true both.2) seen present context)⟩
        else state
      let map (alt : Alt) := alt.map (fun _ => child alt)
      have child_source (alt : Alt) (present : alt ∈ first :: rest) : alt.next = (child alt).source := by
        simp only [child, dite_eq_left present]
      refine ⟨.choice .send other first rest, .choice .send other (map first) (rest.map map), seen,
        .retain (by decide) (Pruning.Menu.map_children child _ child_source), ?_⟩
      intro action after moved active legal
      obtain ⟨direction, recipient, member⟩ := moved.in_choice
      change _ ∈ (first :: rest).map map at member
      obtain ⟨original, present, matching⟩ := List.mem_map.mp member
      have same : child original = after := congrArg Alternative.next matching
      change (action.direction = .receive ∨ peer ≠ action.peer) at legal
      rw [direction, recipient] at legal
      have away : peer ≠ other := legal.resolve_left (by decide)
      simp only [← same, child, dite_eq_left present]
      exact Bool.and_eq_true_iff.mpr ⟨active, decide_eq_true away⟩

/-- When no finite context can perform the selected output, there is an
SI pruning on which every attempted match fails. -/
theorem OutputContext.blocking_pruning {valid : A → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {reference : A} (referenceValid : valid reference)
    (noContext : ¬ OutputContext subsort observe peer label sorts reference) :
    ∃ tree, Prunes .receive observe reference tree ∧
      ∀ {matched : Act} {skipped : List Act} {last : Tree Role Label SortName},
        (Wanted).Subsort subsort matched →
        (∀ action ∈ skipped, (Wanted).CanOvertake action) →
        FollowTrace Tree.observes (skipped ++ [matched]) tree last → False := by
  classical
  let Seed := SearchState subsort observe peer label sorts valid
  let chosen (seed : Seed) := (search_head subsort observe peer label sorts progress seed).choose_spec.choose
  have specification (seed : Seed) :
      ∃ original, observe seed.source original ∧
        Pruning.Rule .receive (fun original next => original = next.source) original (chosen seed) ∧
        ∀ (action : Act) next,
          Head.Step action.direction action.peer action.label action.sorts (chosen seed) next →
          seed.searching = true → (Wanted).CanOvertake action → next.searching = true :=
    ⟨(search_head subsort observe peer label sorts progress seed).choose,
      (search_head subsort observe peer label sorts progress seed).choose_spec.choose_spec⟩
  let start : Seed := ⟨reference, true, referenceValid, fun _ => noContext⟩
  have prunes : Prunes .receive observe reference (Tree.ofHeads chosen start) := by
    refine Prunes.of_coalgebra (a := reference) (b := start) .receive chosen (fun original seed => original = seed.source) ?_ rfl
    rintro _ seed rfl
    obtain ⟨_, exposed, prunes, _⟩ := specification seed
    exact ⟨_, exposed, prunes⟩
  refine ⟨Tree.ofHeads chosen start, prunes, ?_⟩
  intro matched skipped last compared legal steps
  have impossible {skipped : List Act} {seed : Seed} {last : Tree Role Label SortName}
      (steps : FollowTrace Tree.observes (skipped ++ [matched]) (Tree.ofHeads chosen seed) last)
      (active : seed.searching = true) (overtakes : ∀ action ∈ skipped, (Wanted).CanOvertake action) : False := by
    induction skipped generalizing seed with
    | nil =>
      cases steps with
      | cons moved _ =>
        obtain ⟨_, selected, _⟩ := Tree.step_from_unfolding moved
        obtain ⟨_, exposed, policy, _⟩ := specification seed
        obtain ⟨_, original, _⟩ := policy.back_step selected
        exact seed.failure active (OutputContext.of_match subsort observe peer label sorts compared ⟨_, exposed, original⟩)
    | cons action rest ih =>
      cases steps with
      | cons moved suffix =>
        obtain ⟨next, selected, rfl⟩ := Tree.step_from_unfolding moved
        obtain ⟨_, _, _, continues⟩ := specification seed
        exact ih suffix (continues action next selected active (overtakes _ List.mem_cons_self))
          (fun prior member => overtakes prior (List.mem_cons_of_mem _ member))
  exact impossible steps rfl legal

/-- A selected output of an asynchronous subtype has a finite matching
reference context. A search with no such context produces a single-input
pruning that defeats every possible legal match for that output. -/
theorem OutputContext.of_selected_send {Left : Type}
    {left : Observe Role Label SortName Left} {valid : A → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source next : Left} {reference : A} {afterTree : Tree Role Label SortName}
    (typed : AsyncSubSubsort subsort left observe source reference)
    (sends : ObservedStep left .send peer label sorts source next)
    (afterPruning : Prunes .send left next afterTree) (referenceValid : valid reference) :
    OutputContext subsort observe peer label sorts reference := by
  classical
  apply Classical.byContradiction
  intro noContext
  obtain ⟨tree, pruned, rejects⟩ :=
    OutputContext.blocking_pruning subsort observe peer label sorts progress referenceValid noContext
  obtain ⟨p, q, leftPath, rightPath, refines⟩ :=
    typed _ (Prunes.select_head sends afterPruning) _ pruned
  obtain ⟨_, rfl, _⟩ := Follows.singleton_head Tree.observes_functional (Tree.head_graft _) leftPath
  obtain ⟨matched, skipped, tail, rfl, compared, legal, _⟩ := refines.invert_head subsort
  have rightWalk : Follows Tree.observes tree (Path.prepend (skipped ++ [matched]) tail) :=
    (Path.prepend_append skipped [matched] tail).symm ▸ rightPath
  obtain ⟨_, steps, _⟩ := Follows.split_prefix rightWalk
  exact rejects compared legal steps

/-- A finite output context with an upper bound on the number of visible
actions visited before and including the selected send. -/
inductive OutputContextWithin : Nat → A → Prop where
  | output {first selected : Alt} {rest : List Alt} :
      observe state (.choice .send peer first rest) →
      selected ∈ first :: rest → label = selected.label →
      PayloadSubsort subsort sorts selected.sorts → OutputContextWithin (bound + 1) state
  | input {first : Alt} {rest : List Alt} :
      observe state (.choice .receive sender first rest) →
      (∀ alt ∈ first :: rest, OutputContextWithin bound alt.next) →
      OutputContextWithin (bound + 1) state
  | otherOutput {first selected : Alt} {rest : List Alt} :
      peer ≠ recipient → observe state (.choice .send recipient first rest) →
      selected ∈ first :: rest → OutputContextWithin bound selected.next →
      OutputContextWithin (bound + 1) state

theorem OutputContextWithin.excludes_end {state : A} {bound : Nat}
    (context : OutputContextWithin subsort observe peer label sorts bound state)
    (functional : observe.Functional) (ended : observe state .end) : False := by
  cases context with
  | output visible _ _ _ | input visible _ | otherOutput _ visible _ _ =>
    cases functional visible ended

theorem OutputContextWithin.raise {state : A} {bound upper : Nat}
    (context : OutputContextWithin subsort observe peer label sorts bound state) (le : bound ≤ upper) :
    OutputContextWithin subsort observe peer label sorts upper state := by
  induction context generalizing upper with
  | output seen offered sameLabel payload =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ => exact .output seen offered sameLabel payload
  | input seen _ ih =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ => exact .input seen (fun alt member => ih alt member (Nat.le_of_succ_le_succ le))
  | otherOutput different seen offered _ ih =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ => exact .otherOutput different seen offered (ih (Nat.le_of_succ_le_succ le))

theorem OutputContextWithin.unbounded {state : A} {bound : Nat}
    (context : OutputContextWithin subsort observe peer label sorts bound state) :
    OutputContext subsort observe peer label sorts state := by
  induction context with
  | output seen offered sameLabel payload => exact .output seen offered sameLabel payload
  | input seen _ ih => exact .input seen ih
  | otherOutput different seen offered _ ih => exact .otherOutput different seen offered ih

theorem OutputContext.exists_bound {state : A}
    (context : OutputContext subsort observe peer label sorts state) :
    ∃ bound, OutputContextWithin subsort observe peer label sorts bound state := by
  induction context with
  | output seen offered sameLabel payload => exact ⟨1, .output seen offered sameLabel payload⟩
  | input seen _ ih =>
    have bounded (alts : List Alt)
        (each : ∀ alt ∈ alts, ∃ bound, OutputContextWithin subsort observe peer label sorts bound alt.next) :
        ∃ bound, ∀ alt ∈ alts, OutputContextWithin subsort observe peer label sorts bound alt.next := by
      induction alts with
      | nil => exact ⟨0, by simp⟩
      | cons alt tail collect =>
        obtain ⟨bound, witness⟩ := each alt List.mem_cons_self
        obtain ⟨tailBound, tailWitness⟩ := collect (fun child member => each child (List.mem_cons_of_mem _ member))
        refine ⟨max bound tailBound, ?_⟩
        intro child member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact witness.raise subsort observe peer label sorts (Nat.le_max_left _ _)
        · exact (tailWitness child inTail).raise subsort observe peer label sorts (Nat.le_max_right _ _)
    obtain ⟨bound, children⟩ := bounded _ ih
    exact ⟨bound + 1, .input seen children⟩
  | otherOutput different seen offered _ ih =>
    obtain ⟨bound, witness⟩ := ih
    exact ⟨bound + 1, .otherOutput different seen offered witness⟩

/-- A half supertype preserves each available output match. It may
remove input alternatives, whose matching continuations are unnecessary. -/
theorem OutputContextWithin.of_halfSupertype {compare : Observe Role Label SortName B}
    (functional : observe.Functional) {source : A} {target : B} {bound : Nat}
    (context : OutputContextWithin subsort observe peer label sorts bound source)
    (below : HalfSub observe compare source target) :
    OutputContextWithin subsort compare peer label sorts bound target := by
  induction context generalizing target with
  | output visible offered sameLabel payload =>
    obtain ⟨_, ⟨_, seen, move⟩, _⟩ := below.reflect_send functional
      ⟨_, visible, .choose (by exact offered)⟩
    cases move with
    | choose present => exact .output seen present sameLabel payload
  | input visible _ ih =>
    obtain ⟨_, _, old, seen, aligned⟩ := below.heads
    rw [functional old visible] at aligned
    cases aligned with
    | receive keeps =>
      apply OutputContextWithin.input seen
      intro alt present
      obtain ⟨source, old, _, _, continues⟩ := keeps alt present
      exact ih source old continues
  | otherOutput different visible offered _ ih =>
    obtain ⟨_, ⟨_, seen, move⟩, next⟩ := below.reflect_send functional
      ⟨_, visible, .choose (by exact offered)⟩
    cases move with
    | choose present => exact .otherOutput different seen present (ih next)

theorem OutputContext.of_halfSupertype {compare : Observe Role Label SortName B}
    (functional : observe.Functional) {source : A} {target : B}
    (context : OutputContext subsort observe peer label sorts source)
    (below : HalfSub observe compare source target) :
    OutputContext subsort compare peer label sorts target := by
  obtain ⟨_, bounded⟩ := context.exists_bound subsort observe peer label sorts
  exact (bounded.of_halfSupertype subsort observe peer label sorts functional below).unbounded
    subsort compare peer label sorts

end Mpst.Scoped.Local.Async
