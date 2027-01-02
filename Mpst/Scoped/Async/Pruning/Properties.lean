import Mpst.Scoped.Async.Pruning.Trace
import Mpst.Scoped.Syntax.Guards

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}
local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

namespace Pruning.Rule

theorem back_step {resolve : Direction} {related : A → B → Prop}
    {original : Head Role Label SortName A} {selected : Head Role Label SortName B}
    {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName} {after : B}
    (pruning : Rule resolve related original selected)
    (move : Head.Step direction peer label sorts selected after) :
    ∃ residual, Head.Step direction peer label sorts original residual ∧ related residual after := by
  have mapBack {left : List (Alternative Label SortName A)}
      {right : List (Alternative Label SortName B)}
      (includes : Includes (fun b a => related a b) right left)
      (member : (⟨label, sorts, after⟩ : Alternative Label SortName B) ∈ right) :
      ∃ residual, (⟨label, sorts, residual⟩ : Alternative Label SortName A) ∈ left ∧ related residual after := by
    obtain ⟨⟨_, _, residual⟩, present, sameLabel, sameSorts, continues⟩ := includes _ member
    cases sameLabel
    cases sameSorts
    exact ⟨residual, present, continues⟩
  cases pruning with
  | «end» => cases move
  | select includes =>
    cases move with
    | choose member =>
      obtain ⟨residual, present, still⟩ := mapBack includes member
      exact ⟨residual, .choose present, still⟩
  | retain _ originals =>
    cases move with
    | choose member =>
      obtain ⟨residual, present, still⟩ := mapBack originals.backward member
      exact ⟨residual, .choose present, still⟩

end Pruning.Rule

/-- Selecting an output prunes the original type's sends and preserves
all of its receives, so the result is a synchronous subtype. -/
theorem Prunes.send_sync {source : Observe Role Label SortName A} {state : A} {tree : BranchTree}
    (prunes : Prunes .send source state tree) : SyncSub Tree.observes source tree state := by
  let related := fun tree state => Prunes .send source state tree
  apply SyncSub.coinduct Tree.observes source related ?_ tree state prunes
  intro given state chosen
  obtain ⟨head, observed, selection⟩ := Prunes.heads chosen
  refine ⟨given.head, head, rfl, observed, ?_⟩
  generalize given.head = selected at selection ⊢
  cases selection with
  | «end» => exact .end
  | select notice => exact .send notice
  | retain other menu =>
    rename_i direction first rest selected remaining peer
    cases direction with
    | send => exact (other rfl).elim
    | receive => exact .receive menu.forward

/-- Selecting an input makes a synchronous supertype of the original
endpoint, since its received subset suffices for the selected branches. -/
theorem Prunes.receive_sync {source : Observe Role Label SortName A} {state : A} {tree : BranchTree}
    (prunes : Prunes .receive source state tree) : SyncSub source Tree.observes state tree := by
  apply SyncSub.coinduct source Tree.observes (Prunes .receive source) ?_ state tree prunes
  intro state given chosen
  obtain ⟨head, observed, selection⟩ := chosen.heads
  refine ⟨head, given.head, observed, rfl, ?_⟩
  generalize given.head = selected at selection ⊢
  cases selection with
  | «end» => exact .end
  | select notice => exact .receive notice
  | retain other menu =>
    rename_i direction first rest selected remaining peer
    cases direction with
    | send => exact .send menu.forward
    | receive => exact (other rfl).elim

theorem Prunes.back_step {source : Observe Role Label SortName A} {resolve direction : Direction}
    {state : A} {tree after : BranchTree} {peer : Role} {label : Label} {sorts : List SortName}
    (prunes : Prunes resolve source state tree)
    (move : ObservedStep Tree.observes direction peer label sorts tree after) :
    ∃ residual, ObservedStep source direction peer label sorts state residual ∧ Prunes resolve source residual after := by
  obtain ⟨_, observed, selected⟩ := prunes.heads
  obtain ⟨_, root, moves⟩ := move
  obtain ⟨residual, first, continues⟩ := selected.back_step (root.symm ▸ moves)
  exact ⟨residual, ⟨_, observed, first⟩, continues⟩

/-- Every maximal pruned path is an actual maximal path of its source. -/
theorem Prunes.source_path {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree : BranchTree} {path : Linear}
    (prunes : Prunes resolve source state tree) (follows : Follows Tree.observes tree path) :
    Follows source state path := by
  let related := fun state path => ∃ tree, Prunes resolve source state tree ∧ Follows Tree.observes tree path
  apply Follows.coinduct source related ?_ state path ⟨tree, prunes, follows⟩
  rintro current linear ⟨given, chosen, follows⟩
  have first :
      (linear.atIndex 0 = none ∧ Tree.observes given .end) ∨
        ∃ (action : Act) (next : BranchTree), linear.atIndex 0 = some action ∧
          ObservedStep Tree.observes action.direction action.peer action.label action.sorts given next ∧
          Follows Tree.observes next linear.tail := Follows.eq_1 _ _ _ ▸ follows
  rcases first with ⟨ended, root⟩ | ⟨action, next, head, move, tail⟩
  · obtain ⟨_, observed, selected⟩ := chosen.heads
    change given.head = .end at root
    rw [root] at selected
    cases selected
    exact .inl ⟨ended, observed⟩
  · obtain ⟨residual, moved, continues⟩ := chosen.back_step move
    exact .inr ⟨action, residual, head, moved, next, continues, tail⟩

/-- Every finite path of a pruning is an actual path of its source, with
the residual tree still pruning the source continuation. -/
theorem Prunes.back_followTrace {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree after : BranchTree} {trace : List Act}
    (pruned : Prunes resolve source state tree) (walk : FollowTrace Tree.observes trace tree after) :
    ∃ residual, FollowTrace source trace state residual ∧ Prunes resolve source residual after := by
  induction walk generalizing state with
  | empty => exact ⟨state, .empty, pruned⟩
  | cons first _ ih =>
    obtain ⟨next, step, keeps⟩ := pruned.back_step first
    obtain ⟨residual, tail, remains⟩ := ih keeps
    exact ⟨residual, .cons step tail, remains⟩

/-- Maximal matching against a finite tester selects a source run and a
continuation of the same pruning. At the cut, no step of the pruning
can consume a further tester action. -/
theorem Prunes.exists_maximal_match {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree : BranchTree} (pruned : Prunes resolve source state tree) (tested : List Act) :
    ∃ (done pending : List Act) (cut : A) (residual : BranchTree),
      FollowTrace Tree.observes done tree residual ∧ FollowTrace source done state cut ∧
      Prunes resolve source cut residual ∧ Refinement.MatchesPrefix done tested pending ∧
      ¬ ∃ (action : Act) (next : BranchTree) (skipped later : List Act),
        ObservedStep Tree.observes action.direction action.peer action.label action.sorts residual next ∧
        pending = skipped ++ action :: later ∧ ∀ prior ∈ skipped, action.CanOvertake prior := by
  obtain ⟨done, pending, residual, chosen, matched, blocked⟩ :=
    FollowTrace.exists_maximal_match Tree.observes tree tested
  obtain ⟨cut, actual, continues⟩ := pruned.back_followTrace chosen
  exact ⟨done, pending, cut, residual, chosen, actual, continues, matched, blocked⟩

private theorem Prunes.preserves_step {source : Observe Role Label SortName A} (functional : source.Functional)
    {resolve direction : Direction} {state next : A} {tree : BranchTree}
    {peer : Role} {label : Label} {sorts : List SortName}
    (pruned : Prunes resolve source state tree)
    (singleton : direction = resolve → ∀ {first rest}, source state (.choice resolve peer first rest) → rest = [])
    (step : ObservedStep source direction peer label sorts state next) :
    ∃ after, ObservedStep Tree.observes direction peer label sorts tree after ∧
      Prunes resolve source next after := by
  obtain ⟨head, observes, choices⟩ := pruned.heads
  obtain ⟨_, visible, move⟩ := step
  rw [functional visible observes] at move
  generalize atHead : tree.head = prunedHead at choices
  cases choices with
  | «end» => cases move
  | select includes =>
    cases move with
    | choose present =>
      obtain rfl := singleton rfl observes
      obtain ⟨alt, member, labels, signatures, continues⟩ := includes _ List.mem_cons_self
      obtain rfl := List.mem_singleton.mp member
      obtain rfl := List.mem_singleton.mp present
      cases labels
      cases signatures
      exact ⟨_, ⟨_, atHead, .choose List.mem_cons_self⟩, continues⟩
  | retain _ menu =>
    cases move with
    | choose present =>
      obtain ⟨⟨_, _, residual⟩, member, rfl, rfl, continues⟩ := menu.forward _ present
      exact ⟨residual, ⟨_, atHead, .choose member⟩, continues⟩

/-- A step in the other direction survives every selection made by the
pruning. -/
theorem Prunes.retained_step {source : Observe Role Label SortName A} (functional : source.Functional)
    {resolve direction : Direction} {state next : A} {tree : BranchTree}
    {peer : Role} {label : Label} {sorts : List SortName}
    (pruned : Prunes resolve source state tree) (retains : direction ≠ resolve)
    (step : ObservedStep source direction peer label sorts state next) :
    ∃ after, ObservedStep Tree.observes direction peer label sorts tree after ∧
      Prunes resolve source next after :=
  pruned.preserves_step functional (fun same _ => (retains same).elim) step

/-- An action in the resolved direction visits a singleton in the pruning,
so each maximal path must take that exact branch. -/
theorem Prunes.forced_choice {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree after : BranchTree} {peer : Role} {label : Label} {sorts : List SortName}
    (pruned : Prunes resolve source state tree)
    (moved : ObservedStep Tree.observes resolve peer label sorts tree after) :
    Tree.observes tree (.choice resolve peer ⟨label, sorts, after⟩ []) := by
  obtain ⟨_, _, rule⟩ := pruned.heads
  obtain ⟨head, seen, step⟩ := moved
  change tree.head = head at seen
  rw [seen] at rule
  cases rule with
  | «end» => cases step
  | retain keeps _ =>
    cases step
    exact (keeps rfl).elim
  | select _ =>
    cases step with
    | choose offered =>
      have same := (List.mem_singleton.mp offered).symm
      rw [same] at seen
      exact seen

/-- At a head in the resolved direction the pruning selects exactly one
of the available alternatives. -/
theorem Prunes.selected_action {observe : Observe Role Label SortName A} {direction : Direction}
    {state : A} {other : Role} {first : Alternative Label SortName A} {rest : List (Alternative Label SortName A)}
    {tree : BranchTree} (functional : observe.Functional)
    (sees : observe state (.choice direction other first rest)) (pruned : Prunes direction observe state tree) :
    ∃ alt ∈ first :: rest, ∃ after,
      ObservedStep Tree.observes direction other alt.label alt.sorts tree after ∧
      Prunes direction observe alt.next after := by
  obtain ⟨_, observed, shape⟩ := pruned.heads
  obtain rfl := functional observed sees
  generalize head : tree.head = shapeHead at shape
  cases shape with
  | select keeps =>
    obtain ⟨alt, member, sameLabel, sameSorts, child⟩ := keeps _ List.mem_cons_self
    exact ⟨alt, member, _, sameLabel ▸ sameSorts ▸ ⟨_, head, .choose List.mem_cons_self⟩, child⟩
  | retain impossible _ => exact (impossible rfl).elim

/-- Whenever an endpoint reaches a menu in the given direction, that
menu has exactly one alternative. -/
def SingletonMenus (source : Observe Role Label SortName A) (resolve : Direction) (start : A) : Prop :=
  ∀ {trace state}, FollowTrace source trace start state →
    ∀ {peer first rest}, source state (.choice resolve peer first rest) → rest = []

private theorem SingletonMenus.step {source : Observe Role Label SortName A} {resolve : Direction}
    {state next : A} {action : Act} (singleton : SingletonMenus source resolve state)
    (step : ObservedStep source action.direction action.peer action.label action.sorts state next) :
    SingletonMenus source resolve next :=
  fun {_ _} walks {_ _ _} head =>
    singleton ((Run.cons step .empty : FollowTrace source [action] state next).append walks) head

private theorem Prunes.preserves_path {source : Observe Role Label SortName A} (functional : source.Functional)
    {resolve : Direction} {state : A} {tree : BranchTree} {path : Linear}
    (prunes : Prunes resolve source state tree)
    (follows : Follows source state path)
    (singleton : path.Occurs (fun action => action.direction = resolve) → SingletonMenus source resolve state) :
    Follows Tree.observes tree path := by
  let related (tree : BranchTree) (path : Linear) :=
    ∃ state, Prunes resolve source state tree ∧ Follows source state path ∧
      (path.Occurs (fun action => action.direction = resolve) → SingletonMenus source resolve state)
  apply Follows.coinduct Tree.observes related ?_ tree path ⟨state, prunes, follows, singleton⟩
  rintro current linear ⟨state, pruned, walks, fixed⟩
  rcases (Follows.eq_1 _ _ _).mp walks with ⟨ended, visible⟩ | ⟨action, next, first, step, tail⟩
  · obtain ⟨head, observes, choices⟩ := pruned.heads
    generalize atHead : current.head = prunedHead at choices
    rw [functional observes visible] at choices
    cases choices
    exact .inl ⟨ended, atHead⟩
  · obtain ⟨residual, taken, continues⟩ := pruned.preserves_step functional
      (fun same {_ _} head => by
        have unique : SingletonMenus source resolve state := fixed ⟨0, action, first, same⟩
        exact unique .empty head) step
    refine .inr ⟨action, residual, first, taken, next, continues, tail, ?_⟩
    rintro ⟨index, other, atIndex, same⟩
    have unique : SingletonMenus source resolve state := fixed ⟨index + 1, other, atIndex, same⟩
    exact fun {_ _} walks {_ _ _} head => unique.step (action := action) step walks head

/-- Resolving one direction retains every maximal path that only uses the
opposite direction, including paths that revisit recursive states. -/
theorem Prunes.retained_path {source : Observe Role Label SortName A} (functional : source.Functional)
    {resolve : Direction} {state : A} {tree : BranchTree} {path : Linear}
    (prunes : Prunes resolve source state tree)
    (follows : Follows source state path)
    (avoids : ¬ path.Occurs (fun action => action.direction = resolve)) : Follows Tree.observes tree path :=
  prunes.preserves_path functional follows (fun present => (avoids present).elim)

/-- Resolving singleton menus retains every maximal path of the endpoint. -/
theorem Prunes.retains_path_of_singleton_menus {source : Observe Role Label SortName A} (functional : source.Functional)
    {resolve : Direction} {state : A} {tree : BranchTree} {path : Linear}
    (prunes : Prunes resolve source state tree) (singleton : SingletonMenus source resolve state)
    (follows : Follows source state path) : Follows Tree.observes tree path :=
  prunes.preserves_path functional follows (fun _ => singleton)

/-- Every action on an observed local path satisfies a guard predicate
of the initial scoped type. -/
theorem Follows.allGuards {type : Local Role Label SortName 0} {path : Linear}
    {allowed : Direction × Role → Prop} (follows : Follows observes type path)
    (guards : type.AllGuards allowed) {index : Nat} {action : Act}
    (seen : path.atIndex index = some action) : allowed (action.direction, action.peer) := by
  induction index generalizing type path with
  | zero =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨first, _, head, step, _⟩
    · rw [ended] at seen
      cases seen
    · obtain rfl := Option.some.inj (seen.symm.trans head)
      exact ((observes_step_iff.mp step).allGuards guards).1
  | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨_, _, _, step, rest⟩
    · rw [Path.eq_end ended] at seen
      cases seen
    · exact ih rest ((observes_step_iff.mp step).allGuards guards).2 seen

/-- An action present in the syntax of a validated local type occurs on
at least one maximal path. -/
theorem allGuards_of_maximal_paths [DecidableEq Label] {type : Local Role Label SortName 0}
    {allowed : Direction × Role → Prop}
    (guarded : type.guarded) (distinct : type.distinctLabels)
    (eachPath : ∀ path, Follows observes type path →
      ∀ index action, path.atIndex index = some action → allowed (action.direction, action.peer)) :
    type.AllGuards allowed := by
  apply Local.allGuards_of_reachable_steps
  intro trace state next action walked moves
  let pack (action : Direction × Role × Label × List SortName) : Act :=
    ⟨action.1, action.2.1, action.2.2.1, action.2.2.2⟩
  have prefixRun :
      Run (fun act : Act => Local.Step act.direction act.peer act.label act.sorts)
        (trace.map pack) type state := by
    clear moves guarded distinct eachPath
    induction walked with
    | empty => exact .empty
    | cons step _ ih => exact .cons step ih
  have whole := prefixRun.append (.cons (event := pack action) moves .empty)
  obtain ⟨tree, residual, prunes, walkedPrefix⟩ :=
    exists_pruning_of_local_run (resolve := .send) guarded distinct whole
  obtain ⟨tail, walks⟩ := Tree.exists_path residual
  let path := Path.prepend (trace.map pack ++ [pack action]) tail
  have full := prunes.source_path (walkedPrefix.prepend_path walks)
  have seen : path.Occurs (· = pack action) :=
    Path.occurs_prepend.mpr (.inl ⟨pack action, List.mem_append_right _ List.mem_cons_self, rfl⟩)
  obtain ⟨index, _, head, rfl⟩ := seen
  exact eachPath path full index (pack action) head

private theorem Prunes.resolved_step_eq {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree left right : BranchTree} {first last : Act}
    (pruned : Prunes resolve source state tree)
    (resolved : first.direction = resolve)
    (step : ObservedStep Tree.observes first.direction first.peer first.label first.sorts tree left)
    (other : ObservedStep Tree.observes last.direction last.peer last.label last.sorts tree right) :
    first = last ∧ left = right := by
  obtain ⟨direction, peer, label, sorts⟩ := first
  obtain ⟨kind, sender, name, signature⟩ := last
  change direction = resolve at resolved
  subst direction
  obtain ⟨visible, firstHead, firstStep⟩ := step
  obtain ⟨_, otherHead, otherStep⟩ := other
  obtain ⟨_, _, selection⟩ := pruned.heads
  change tree.head = visible at firstHead
  rw [firstHead] at selection
  rw [← Tree.observes_functional firstHead otherHead] at otherStep
  change Head.Step resolve peer label sorts visible left at firstStep
  change Head.Step kind sender name signature visible right at otherStep
  cases firstStep with
  | choose firstMember =>
    cases selection with
    | retain impossible _ => exact (impossible rfl).elim
    | select _ =>
      cases otherStep with
      | choose otherMember =>
        obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj
          ((List.mem_singleton.mp firstMember).trans (List.mem_singleton.mp otherMember).symm)
        exact ⟨rfl, rfl⟩

/-- A path that uses only the pruned direction is the only maximal path
of that pruning. At each visited node the selected direction has one branch. -/
theorem Prunes.unique_path_of_resolved_actions
    {source : Observe Role Label SortName A} {resolve : Direction} {state : A} {tree : BranchTree}
    {first last : Linear} (pruned : Prunes resolve source state tree)
    (walks : Follows Tree.observes tree first) (other : Follows Tree.observes tree last)
    (fixed : ∀ index action, first.atIndex index = some action → action.direction = resolve) :
    first = last := by
  have agrees (index : Nat) : first.atIndex index = last.atIndex index := by
    induction index generalizing state tree first last with
    | zero | succ index ih =>
      rcases (Follows.eq_1 _ _ _).mp walks with ⟨ends, exposed⟩ | ⟨a, after, head, step, tail⟩
      · rcases (Follows.eq_1 _ _ _).mp other with ⟨stops, _⟩ | ⟨_, _, _, ⟨_, seen, moves⟩, _⟩
        · rw [Path.eq_end ends, Path.eq_end stops]
        · rw [Tree.observes_functional seen exposed] at moves
          cases moves
      · rcases (Follows.eq_1 _ _ _).mp other with ⟨_, exposed⟩ | ⟨b, next, firstAt, moves, pending⟩
        · obtain ⟨_, seen, takes⟩ := step
          rw [Tree.observes_functional seen exposed] at takes
          cases takes
        · obtain ⟨rfl, rfl⟩ := pruned.resolved_step_eq (fixed 0 a head) step moves
          first
          | exact head.trans firstAt.symm
          | obtain ⟨_, _, rest⟩ := pruned.back_step step
            exact ih rest tail pending (fun k action shown => fixed (k + 1) action shown)
  exact Path.ext (funext agrees)

end Mpst.Scoped.Local.Async
