import Mpst.Scoped.AsyncAssociationOutputContext

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "T" => Tree Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)
local notation "Alt" => Alternative Label SortName B

variable (subsort : SortName → SortName → Prop)
variable (right : Observe Role Label SortName B)
variable (peer : Role) (label : Label) (sorts : List SortName)

local notation "Wanted" => (Action.mk Direction.send peer label sorts : Act)

/-- Remove the selected output. Earlier inputs keep all alternatives.
Earlier outputs keep precisely those alternatives that can supply a match. -/
inductive SendContext : B → B → Prop where
  | send {first picked : Alt} {rest : List Alt} :
      right before (.choice .send peer first rest) →
      ((first :: rest).map Alternative.label).Nodup →
      picked ∈ first :: rest → picked.label = label →
      PayloadSubsort subsort sorts picked.sorts →
      SendContext before picked.next
  | earlierInput {other : Role} {first : Alt} {rest : List Alt} (next : Alt → B) :
      right before (.choice .receive other first rest) →
      right after (.choice .receive other (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ first :: rest, SendContext alt.next (next alt)) →
      SendContext before after
  | earlierOutput {other : Role} {first kept : Alt} {rest remaining : List Alt} (next : Alt → B) :
      peer ≠ other → right before (.choice .send other first rest) →
      right after (.choice .send other (kept.map (fun _ => next kept))
        (remaining.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ kept :: remaining, alt ∈ first :: rest) →
      (∀ alt ∈ kept :: remaining, SendContext alt.next (next alt)) →
      (∀ alt ∈ first :: rest, alt ∉ kept :: remaining → ¬ OutputContext subsort right peer label sorts alt.next) →
      SendContext before after

/-- Maximal paths that take the selected output in the original pruning
are paths of the residual pruning once that output is removed. -/
private def RemovesOnPaths (source residual : T) : Prop :=
  ∀ {matched : Act} {skipped : List Act} {tail : Linear},
    (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
    Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
    Follows Tree.observes residual (Path.prepend skipped tail)

private theorem rejects_path {source : T}
    (rejects : ∀ {matched : Act} {skipped : List Act} {last : T},
      (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
      FollowTrace Tree.observes (skipped ++ [matched]) source last → False) {matched : Act}
    {skipped : List Act} {tail : Linear}
    (compared : (Wanted).Subsort subsort matched) (legal : ∀ prior ∈ skipped, (Wanted).CanOvertake prior)
    (walk : Follows Tree.observes source (Path.prepend skipped (.cons matched tail))) : False := by
  have expanded : Follows Tree.observes source (Path.prepend (skipped ++ [matched]) tail) :=
    (Path.prepend_append skipped [matched] tail).symm ▸ walk
  obtain ⟨_, steps, _⟩ := Follows.split_prefix expanded
  exact rejects compared legal steps

private theorem lift_at_send (functional : right.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before : B} {first picked : Alt} {rest : List Alt} {tree : T}
    (validSource : valid before)
    (head : right before (.choice .send peer first rest))
    (distinct : ((first :: rest).map Alternative.label).Nodup)
    (offered : picked ∈ first :: rest) (sameLabel : picked.label = label)
    (pruned : Prunes .receive right picked.next tree) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts source tree := by
  let action : Act := ⟨.send, peer, picked.label, picked.sorts⟩
  have moved : ObservedStep right .send peer picked.label picked.sorts before picked.next :=
    ⟨_, head, .choose (by cases picked; exact offered)⟩
  obtain ⟨source, pruning, step⟩ :=
    Prunes.prepend_trace functional progress validSource
      (.cons moved .empty : FollowTrace right [action] before picked.next) pruned
  refine ⟨source, pruning, ?_⟩
  intro matched skipped tail compared legal walk
  cases step with
  | cons firstStep done =>
    cases done
    obtain ⟨_, seen, rule⟩ := pruning.heads
    rw [functional seen head] at rule
    generalize root : source.head = view at rule
    cases rule with
    | retain _ aligned =>
      have unique := aligned.labels ▸ distinct
      obtain ⟨branch, present, out, split, remaining⟩ := walk.choice_head Tree.observes_functional root
      cases skipped with
      | nil =>
        obtain ⟨sameAction, sameTail⟩ := Path.cons_injective split
        have branchLabel : branch.label = picked.label :=
          ((congrArg Action.label sameAction).symm.trans compared.2.2.1.symm).trans sameLabel.symm
        obtain ⟨_, shown, moved⟩ := firstStep
        obtain rfl := Tree.observes_functional shown root
        cases moved with
        | choose chosen =>
          have same := Alternative.eq_of_label unique present chosen branchLabel
          cases same
          exact sameTail.symm ▸ remaining
      | cons crossed earlier =>
        obtain ⟨sameAction, _⟩ := Path.cons_injective split
        have allowed := legal crossed List.mem_cons_self
        rw [sameAction] at allowed
        simp [Action.CanOvertake] at allowed

private theorem lift_past_input
    {before : B} {other : Role} {original : Alt} {first : Alt} {rest : List Alt}
    {residual child newChild : T}
    (head : right before (.choice .receive other first rest)) (present : original ∈ first :: rest)
    (pruned : Prunes .receive right original.next newChild)
    (kept : ObservedStep Tree.observes .receive other original.label original.sorts residual child)
    (continues : RemovesOnPaths subsort peer label sorts newChild child) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts source residual := by
  let action : Act := ⟨.receive, other, original.label, original.sorts⟩
  let source := Tree.graft (.choice .receive other ⟨original.label, original.sorts, newChild⟩ [])
  have moved : ObservedStep right .receive other original.label original.sorts before original.next :=
    ⟨_, head, .choose (by cases original; exact present)⟩
  refine ⟨source, Prunes.select_head moved pruned, ?_⟩
  intro matched skipped tail compared legal walk
  obtain ⟨out, split, remaining⟩ := Follows.singleton_head Tree.observes_functional (Tree.head_graft _) walk
  cases skipped with
  | nil =>
    have direction := congrArg Action.direction (Path.cons_injective split).1
    cases compared.1.trans direction
  | cons crossed earlier =>
    obtain ⟨sameAction, sameTail⟩ := Path.cons_injective split
    subst crossed
    subst out
    have shorter := continues compared (fun prior found => legal prior (List.mem_cons_of_mem _ found)) remaining
    exact FollowTrace.prepend_path (trace := [action]) (.cons kept .empty) shorter

private theorem valid_menu (functional : right.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source : B} {head : Head Role Label SortName B} (root : valid source) (seen : right source head) :
    ∀ alt ∈ head.alternatives, valid alt.next := by
  obtain ⟨_, visible, continues⟩ := progress source root
  obtain rfl := functional visible seen
  exact continues

private theorem lift_past_output (functional : right.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before after : B} {other : Role} {first kept : Alt} {rest remaining : List Alt}
    (next : Alt → B) (different : peer ≠ other)
    (head : right before (.choice .send other first rest))
    (residualHead : right after (.choice .send other (kept.map (fun _ => next kept))
      (remaining.map fun alt => alt.map (fun _ => next alt))))
    (dropped : ∀ alt ∈ first :: rest, alt ∉ kept :: remaining → ¬ OutputContext subsort right peer label sorts alt.next)
    (children : ∀ alt ∈ first :: rest, valid alt.next)
    (recurse : ∀ alt ∈ kept :: remaining,
      ∀ {tree}, valid alt.next → Prunes .receive right (next alt) tree →
        ∃ source, Prunes .receive right alt.next source ∧ RemovesOnPaths subsort peer label sorts source tree)
    {residual : T} (pruned : Prunes .receive right after residual) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts source residual := by
  classical
  let Advances (alt : Alt) (source : T) : Prop :=
    ∀ {matched : Act} {skipped : List Act} {tail : Linear},
      (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
      Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
      ∃ after, ObservedStep Tree.observes .send other alt.label alt.sorts residual after ∧
        Follows Tree.observes after (Path.prepend skipped tail)
  have choice (alt : Alt) (present : alt ∈ first :: rest) :
      ∃ source, Prunes .receive right alt.next source ∧ Advances alt source := by
    by_cases retained : alt ∈ kept :: remaining
    · have continuation : ObservedStep right .send other alt.label alt.sorts after (next alt) := by
        refine ⟨_, residualHead, .choose ?_⟩
        exact List.mem_map_of_mem (f := fun branch => branch.map fun _ => next branch) retained
      obtain ⟨child, moved, cut⟩ := pruned.retained_step functional (by decide) continuation
      obtain ⟨source, chosen, follows⟩ := recurse alt retained (children alt present) cut
      exact ⟨source, chosen, fun compared legal path => ⟨_, moved, follows compared legal path⟩⟩
    · obtain ⟨source, prunes, rejects⟩ := OutputContext.blocking_pruning subsort right peer label sorts
        progress (children alt present) (dropped alt present retained)
      exact ⟨source, prunes, fun compared legal path =>
        (rejects_path subsort peer label sorts rejects compared legal path).elim⟩
  let child (alt : Alt) : T :=
    if present : alt ∈ first :: rest then (choice alt present).choose else Tree.graft .end
  let put (alt : Alt) : Alternative Label SortName T := alt.map (fun _ => child alt)
  let root := Tree.graft (.choice .send other (put first) (rest.map put))
  have grafted : Tree.observes root (.choice .send other (put first) (rest.map put)) := Tree.head_graft _
  have rootPrunes : Prunes .receive right before root := by
    apply (Prunes.eq_1 _ _ _ _).mpr
    refine ⟨_, head, grafted.symm ▸ Pruning.Rule.retain (by decide) ?_⟩
    apply Pruning.Menu.map_children child
    intro alt present
    simpa only [child, dite_eq_left present] using (choice alt present).choose_spec.1
  refine ⟨root, rootPrunes, ?_⟩
  intro matched skipped tail compared legal walk
  obtain ⟨alt, offered, out, split, follows⟩ := walk.choice_head Tree.observes_functional grafted
  change alt ∈ (first :: rest).map put at offered
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp offered
  cases skipped with
  | nil =>
    have sameAction := (Path.cons_injective split).1
    exact (different (compared.2.1.trans (congrArg Action.peer sameAction))).elim
  | cons crossed earlier =>
    obtain ⟨sameAction, sameTail⟩ := Path.cons_injective split
    subst crossed
    subst out
    have carries : Advances original (child original) := by
      have same : child original = (choice original present).choose := by simp only [child, dite_eq_left present]
      rw [same]
      intro matched skipped tail compared legal walk
      exact (choice original present).choose_spec.2 compared legal walk
    obtain ⟨after, moved, afterWalk⟩ := carries compared (fun prior found => legal prior (List.mem_cons_of_mem _ found)) follows
    exact FollowTrace.prepend_path (trace := [⟨.send, other, original.label, original.sorts⟩])
      (.cons moved .empty) afterWalk

private theorem SendContext.lift_pruning (functional : right.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before after : B} {tree : T} (context : SendContext subsort right peer label sorts before after)
    (validSource : valid before) (pruned : Prunes .receive right after tree) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts source tree := by
  induction context generalizing tree with
  | send exposed distinct offered sameLabel _ =>
    exact lift_at_send subsort right peer label sorts functional progress validSource exposed distinct offered sameLabel pruned
  | earlierInput next exposed residualHead _ ih =>
    obtain ⟨alt, present, child, moved, cut⟩ := pruned.selected_action functional residualHead
    change alt ∈ (_ :: _).map (fun (branch : Alt) => branch.map (fun _ => next branch)) at present
    obtain ⟨before, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨source, pruning, transfer⟩ :=
      ih before member (valid_menu right functional progress validSource exposed _ member) cut
    exact lift_past_input subsort right peer label sorts exposed member pruning moved transfer
  | earlierOutput next different exposed residualHead _ _ dropped ih =>
    exact lift_past_output subsort right peer label sorts functional progress next different exposed residualHead dropped
      (valid_menu right functional progress validSource exposed) ih pruned

/-- Consuming a selected send preserves asynchronous subtyping against a
residual that keeps every matching earlier branch. -/
theorem SendContext.residual_subtype {left : Observe Role Label SortName A} {valid : B → Prop}
    (functional : right.Functional)
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source next : A} {before after : B}
    (typed : AsyncSubSubsort subsort left right source before)
    (selected : ObservedStep left .send peer label sorts source next)
    (context : SendContext subsort right peer label sorts before after) (validSource : valid before) :
    AsyncSubSubsort subsort left right next after := by
  intro leftTree leftPrunes rightTree rightPrunes
  obtain ⟨root, prunes, removes⟩ := context.lift_pruning subsort right peer label sorts functional progress validSource rightPrunes
  obtain ⟨p, q, followsLeft, followsRight, sub⟩ := typed _ (Prunes.select_head selected leftPrunes) _ prunes
  obtain ⟨leftTail, rfl, leftWalk⟩ := followsLeft.singleton_head Tree.observes_functional (Tree.head_graft _)
  obtain ⟨matched, skipped, rightTail, rfl, compared, legal, continues⟩ := sub.invert_head subsort
  exact ⟨leftTail, Path.prepend skipped rightTail, leftWalk, removes compared legal followsRight, continues⟩

end Mpst.Scoped.Local.Async
