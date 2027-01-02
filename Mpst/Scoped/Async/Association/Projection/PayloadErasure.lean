import Mpst.Scoped.Async.Association.Variance.LocalSubtyping
import Mpst.Scoped.Async.Pruning.Schedule

namespace Mpst.Scoped.Local

variable {Role Label SortName A B : Type}

/-- Retain a branch's label and continuation, dropping its payload sorts. -/
def Alternative.erasePayloads (alt : Alternative Label SortName A) : Alternative Label Unit A :=
  ⟨alt.label, [], alt.next⟩

/-- Drop payload sorts without changing the order or control of a menu. -/
def Head.erasePayloads : Head Role Label SortName A → Head Role Label Unit A
  | .end => .end
  | .choice direction peer first rest =>
    .choice direction peer first.erasePayloads (rest.map Alternative.erasePayloads)

@[simp] theorem Head.erasePayloads_labels (head : Head Role Label SortName A) :
    (head.erasePayloads.alternatives.map Alternative.label) = head.alternatives.map Alternative.label := by
  cases head <;> simp [Head.erasePayloads, Head.alternatives, List.map_map, Function.comp_def, Alternative.erasePayloads]

/-- Observe the same endpoint states with payload-free heads. -/
def Observe.erasePayloads (observe : Observe Role Label SortName A) : Observe Role Label Unit A :=
  fun state head => ∃ typed, observe state typed ∧ typed.erasePayloads = head

theorem Observe.erasePayloads_functional {observe : Observe Role Label SortName A}
    (functional : observe.Functional) : observe.erasePayloads.Functional := by
  rintro _ _ _ ⟨_, before, rfl⟩ ⟨_, after, rfl⟩
  exact congrArg Head.erasePayloads (functional before after)

namespace Async

local notation "T" => Tree Role Label SortName
local notation "E" => Tree Role Label Unit
local notation "Linear" => Path (Action Role Label SortName)

theorem _root_.Mpst.Scoped.Local.Head.Step.erasePayloads_map {head : Head Role Label SortName A} {action : Action Role Label SortName}
    {next : A} (moved : Head.Step action.direction action.peer action.label action.sorts head next) (f : A → B) :
    Head.Step action.erasePayloads.direction action.erasePayloads.peer action.erasePayloads.label
      action.erasePayloads.sorts (head.erasePayloads.map f) (f next) := by
  cases action
  cases moved with
  | choose member =>
    apply Head.Step.choose
    simpa [Head.erasePayloads, Head.map, List.map_map, Alternative.map, Alternative.erasePayloads,
      Function.comp_def, Action.erasePayloads] using
      (List.mem_map.mpr ⟨_, member, rfl⟩ :
        _ ∈ (_ :: _).map (fun alt : Alternative Label SortName A => alt.erasePayloads.map f))

/-- An erased head step selects a branch of the original head. -/
theorem _root_.Mpst.Scoped.Local.Head.Step.of_erased {head : Head Role Label SortName A}
    {action : Action Role Label Unit} {next : A}
    (moved : Head.Step action.direction action.peer action.label action.sorts head.erasePayloads next) :
    ∃ original : Action Role Label SortName,
      original.erasePayloads = action ∧ Head.Step original.direction original.peer original.label original.sorts head next := by
  cases head with
  | «end» => cases moved
  | choice direction peer first rest =>
    obtain ⟨sameDirection, samePeer, member⟩ := moved.in_choice
    change _ ∈ (first :: rest).map Alternative.erasePayloads at member
    obtain ⟨alt, original, same⟩ := List.mem_map.mp member
    obtain ⟨name, sorts, continuation⟩ := Alternative.mk.inj same
    have mapped : (⟨direction, peer, alt.label, alt.sorts⟩ : Action Role Label SortName).erasePayloads = action := by
      cases action
      simp_all [Alternative.erasePayloads, Action.erasePayloads]
    exact ⟨⟨direction, peer, alt.label, alt.sorts⟩, mapped, continuation ▸ .choose (by cases alt; exact original)⟩

variable (observe : Observe Role Label SortName A) (resolve : Direction)

private structure PruningSeed where
  source : A
  erased : E
  pruned : Prunes resolve observe.erasePayloads source erased

private theorem restore_menu {source : List (Alternative Label SortName A)}
    {erased : List (Alternative Label Unit E)}
    (kept : Pruning.Menu (Prunes resolve observe.erasePayloads) (source.map Alternative.erasePayloads) erased) :
    ∃ annotated : List (Alternative Label SortName (PruningSeed observe resolve)),
      Pruning.Menu (fun a b => a = b.source) source annotated ∧
      annotated.map (fun alt => alt.erasePayloads.map PruningSeed.erased) = erased := by
  induction source generalizing erased with
  | nil => cases kept; exact ⟨[], .nil, rfl⟩
  | cons first rest ih =>
    cases kept with
    | cons label sorts next keeps =>
      obtain ⟨annotated, same, mapped⟩ := ih keeps
      let seed : PruningSeed observe resolve := ⟨first.next, _, next⟩
      refine ⟨first.map (fun _ => seed) :: annotated, .cons rfl rfl rfl same, ?_⟩
      simp only [List.map_cons, mapped, List.cons.injEq, and_true]
      exact Alternative.mk.injEq _ _ _ _ _ _ |>.mpr ⟨label, sorts, rfl⟩

private theorem restore_head (seed : PruningSeed observe resolve) :
    ∃ annotated : Head Role Label SortName (PruningSeed observe resolve),
      (∃ head, observe seed.source head ∧ Pruning.Rule resolve (fun a b => a = b.source) head annotated) ∧
      annotated.erasePayloads.map PruningSeed.erased = seed.erased.head := by
  obtain ⟨_, ⟨head, seen, rfl⟩, rule⟩ := seed.pruned.heads
  generalize exposed : seed.erased.head = erased at rule
  cases head with
  | «end» =>
    cases rule
    exact ⟨.end, ⟨.end, seen, .end⟩, rfl⟩
  | choice direction peer first rest =>
    cases rule with
    | select covered =>
      rename_i selected
      obtain ⟨original, offered, label, sorts, next⟩ := covered _ List.mem_cons_self
      change original ∈ (first :: rest).map Alternative.erasePayloads at offered
      obtain ⟨alt, member, rfl⟩ := List.mem_map.mp offered
      let target : PruningSeed observe resolve := ⟨alt.next, _, next⟩
      let branch := alt.map (fun _ => target)
      refine ⟨.choice resolve peer branch [], ?_, ?_⟩
      · refine ⟨_, seen, ?_⟩
        apply Pruning.Rule.select
        intro a present
        obtain rfl := List.mem_singleton.mp present
        exact ⟨alt, member, rfl, rfl, rfl⟩
      · have branchEq : branch.erasePayloads.map PruningSeed.erased = selected :=
          Alternative.mk.injEq _ _ _ _ _ _ |>.mpr ⟨label.symm, sorts.symm, rfl⟩
        simp [Head.erasePayloads, Head.map, branchEq]
    | retain different menu =>
      obtain ⟨annotated, paired, mapped⟩ := restore_menu observe resolve (source := first :: rest) menu
      cases annotated with
      | nil => cases paired
      | cons firstKept restKept =>
        have retained : Pruning.Rule resolve (fun a b => a = b.source)
            (.choice direction peer first rest) (.choice direction peer firstKept restKept) :=
          .retain different paired
        refine ⟨.choice direction peer firstKept restKept, ⟨_, seen, retained⟩, ?_⟩
        obtain ⟨sameFirst, sameRest⟩ := List.cons.inj mapped
        simp only [Head.erasePayloads, Head.map, List.map_map, Function.comp_def, sameFirst, sameRest]

private theorem follows_restored
    {heads : PruningSeed observe resolve → Head Role Label SortName (PruningSeed observe resolve)}
    (aligned : ∀ seed, (heads seed).erasePayloads.map PruningSeed.erased = seed.erased.head)
    {seed : PruningSeed observe resolve} {path : Linear}
    (walk : Follows Tree.observes (Tree.ofHeads heads seed) path) :
    Follows Tree.observes seed.erased (path.map Action.erasePayloads) := by
  let related (tree : E) (path : Path (Action Role Label Unit)) :=
    ∃ (seed : PruningSeed observe resolve) (typed : Linear), tree = seed.erased ∧
      path = typed.map Action.erasePayloads ∧ Follows Tree.observes (Tree.ofHeads heads seed) typed
  apply Follows.coinduct Tree.observes related ?_ seed.erased _ ⟨seed, path, rfl, rfl, walk⟩
  rintro _ _ ⟨seed, typed, rfl, rfl, walk⟩
  rcases (Follows.eq_1 _ _ _).mp walk with ⟨empty, ended⟩ | ⟨action, next, here, step, after⟩
  · rw [Tree.observes, Tree.head_ofHeads] at ended
    apply Or.inl
    refine ⟨by simp [Path.map, empty], ?_⟩
    rw [Tree.observes, ← aligned seed]
    cases head : heads seed with
    | «end» => rfl
    | choice _ _ _ _ => rw [head] at ended; cases ended
  · obtain ⟨child, chosen, rfl⟩ := Tree.step_from_unfolding (action := action) step
    exact .inr ⟨action.erasePayloads, child.erased, by simp [Path.map, here],
      ⟨_, (aligned seed).symm, chosen.erasePayloads_map PruningSeed.erased⟩,
      child, typed.tail, rfl, rfl, after⟩

private theorem restore_pruning {state : A} {erased : E}
    (pruned : Prunes resolve observe.erasePayloads state erased) :
    ∃ original : T, Prunes resolve observe state original ∧
      ∀ path, Follows Tree.observes original path → Follows Tree.observes erased (path.map Action.erasePayloads) := by
  classical
  let heads (seed : PruningSeed observe resolve) := (restore_head observe resolve seed).choose
  let seed : PruningSeed observe resolve := ⟨state, erased, pruned⟩
  let related (source : A) (tree : T) : Prop :=
    ∃ seed : PruningSeed observe resolve, source = seed.source ∧ tree = Tree.ofHeads heads seed
  refine ⟨Tree.ofHeads heads seed, ?_, ?_⟩
  · apply Prunes.coinduct resolve observe related ?_ state _ ⟨seed, rfl, rfl⟩
    rintro _ _ ⟨seed, rfl, rfl⟩
    obtain ⟨⟨head, seen, rule⟩, _⟩ := (restore_head observe resolve seed).choose_spec
    refine ⟨head, seen, ?_⟩
    rw [Tree.head_ofHeads]
    exact rule.map_right (Tree.ofHeads heads) (fun same => ⟨_, same, rfl⟩)
  · intro path follows
    exact follows_restored observe resolve (fun seed => (restore_head observe resolve seed).choose_spec.2) follows

/-- Asynchronous subtyping with payload variance implies ordinary
asynchronous subtyping after erasing all payload sorts. -/
theorem AsyncSubSubsort.erasePayloads {subsort : SortName → SortName → Prop}
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (typed : AsyncSubSubsort subsort left right a b) :
    AsyncSub left.erasePayloads right.erasePayloads a b := by
  intro output leftPruned input rightPruned
  obtain ⟨originalOut, outPruned, outPaths⟩ := restore_pruning left .send leftPruned
  obtain ⟨originalIn, inPruned, inPaths⟩ := restore_pruning right .receive rightPruned
  obtain ⟨p, q, first, last, related⟩ := typed originalOut outPruned originalIn inPruned
  exact ⟨_, _, outPaths p first, inPaths q last, related.erasePayloads subsort⟩

end Async
end Mpst.Scoped.Local
