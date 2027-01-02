import Mpst.Scoped.Async.Association.Context.Output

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

/-- Remove the selected output under a finite prefix. Earlier inputs keep
every alternative. A discarded output branch must satisfy the given
condition after extending the prefix by its action. -/
inductive SendContextWith (canDiscard : List Act → B → Prop) : List Act → B → B → Prop where
  | send {first picked : Alt} {rest : List Alt} :
      right before (.choice .send peer first rest) →
      ((first :: rest).map Alternative.label).Nodup →
      picked ∈ first :: rest → picked.label = label →
      PayloadSubsort subsort sorts picked.sorts →
      SendContextWith canDiscard history before picked.next
  | earlierInput {other : Role} {first : Alt} {rest : List Alt} (next : Alt → B) :
      right before (.choice .receive other first rest) →
      right after (.choice .receive other (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ first :: rest,
        SendContextWith canDiscard (history ++ [⟨.receive, other, alt.label, alt.sorts⟩]) alt.next (next alt)) →
      SendContextWith canDiscard history before after
  | earlierOutput {other : Role} {first kept : Alt} {rest remaining : List Alt} (next : Alt → B) :
      peer ≠ other → right before (.choice .send other first rest) →
      right after (.choice .send other (kept.map (fun _ => next kept))
        (remaining.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ kept :: remaining, alt ∈ first :: rest) →
      (∀ alt ∈ kept :: remaining,
        SendContextWith canDiscard (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) alt.next (next alt)) →
      (∀ alt ∈ first :: rest, alt ∉ kept :: remaining →
        canDiscard (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) alt.next) →
      SendContextWith canDiscard history before after

/-- The context that keeps all earlier branches able to supply the output. -/
abbrev SendContext (before after : B) : Prop :=
  SendContextWith subsort right peer label sorts
    (fun _ state => ¬ OutputContext subsort right peer label sorts state) [] before after

theorem SendContextWith.has_output {canDiscard : List Act → B → Prop} {history : List Act} {before after : B}
    (context : SendContextWith subsort right peer label sorts canDiscard history before after) :
    OutputContext subsort right peer label sorts before := by
  induction context with
  | send visible _ offered label payload => exact .output visible offered label.symm payload
  | earlierInput _ visible _ _ ih => exact .input visible ih
  | earlierOutput _ different visible _ included _ _ ih =>
    exact .otherOutput different visible (included _ List.mem_cons_self) (ih _ List.mem_cons_self)

/-- A chosen SI pruning of a discarded branch defeats every matching
path that would refine the given continuation after the overtaken prefix. -/
def RejectsOutputMatch (leftTree : T) (history : List Act) (source : T) : Prop :=
  ∀ {matched : Act} {skipped : List Act} {tail leftPath : Linear},
    (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
    Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
    Follows Tree.observes leftTree leftPath →
    RefinesSubsort subsort leftPath (Path.prepend (history ++ skipped) tail) → False

/-- A discarded branch cannot match if its preceding history records a
FIFO label prefix that no path of the chosen SO pruning can follow. -/
theorem RejectsOutputMatch.of_fifo {leftTree source : T} {history : List Act} {channel : Direction × Role}
    {trace : List (Action Role Label Unit)}
    (recorded : ChannelPrefix channel (Path.prepend (history.map Action.erasePayloads) .end) trace)
    (absent : ∀ {path}, Follows Tree.observes leftTree path →
      ¬ ChannelPrefix channel (path.map Action.erasePayloads) trace) :
    RejectsOutputMatch subsort peer label sorts leftTree history source := by
  intro matched skipped tail leftPath _ _ _ walk refinement
  apply absent walk
  apply (refinement.channel_prefix_iff subsort).mpr
  rw [Path.map_prepend, List.map_append, Path.prepend_append]
  exact recorded.extend_history _

/-- Reject matches whose selected output is within the admitted positions
of the original reference path. Positions start at zero. -/
def RejectsOutputMatchWhen (admitted : Nat → Prop) (leftTree : T) (history : List Act) (source : T) : Prop :=
  ∀ {matched : Act} {skipped : List Act} {tail leftPath : Linear},
    admitted (history.length + skipped.length) →
    (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
    Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
    Follows Tree.observes leftTree leftPath →
    RefinesSubsort subsort leftPath (Path.prepend (history ++ skipped) tail) → False

/-- Every matching path whose residual refines the chosen continuation
can delete the selected output and follow the given residual pruning. -/
private def RemovesOnPaths (admitted : Nat → Prop) (leftTree : T) (history : List Act) (source residual : T) : Prop :=
  ∀ {matched : Act} {skipped : List Act} {tail leftPath : Linear},
    admitted (history.length + skipped.length) →
    (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
    Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
    Follows Tree.observes leftTree leftPath →
    RefinesSubsort subsort leftPath (Path.prepend (history ++ skipped) tail) →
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
    {before : B} {first picked : Alt} {rest : List Alt} {tree leftTree : T} {history : List Act} {admitted : Nat → Prop}
    (validSource : valid before)
    (head : right before (.choice .send peer first rest))
    (distinct : ((first :: rest).map Alternative.label).Nodup)
    (offered : picked ∈ first :: rest) (sameLabel : picked.label = label)
    (pruned : Prunes .receive right picked.next tree) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts admitted leftTree history source tree := by
  let action : Act := ⟨.send, peer, picked.label, picked.sorts⟩
  have moved : ObservedStep right .send peer picked.label picked.sorts before picked.next :=
    ⟨_, head, .choose (by cases picked; exact offered)⟩
  obtain ⟨source, pruning, step⟩ :=
    Prunes.prepend_trace functional progress validSource
      (.cons moved .empty : FollowTrace right [action] before picked.next) pruned
  refine ⟨source, pruning, ?_⟩
  intro matched skipped tail leftPath _ compared legal walk _ _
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
    {residual child newChild leftTree : T} {history : List Act} {admitted : Nat → Prop}
    (head : right before (.choice .receive other first rest)) (present : original ∈ first :: rest)
    (pruned : Prunes .receive right original.next newChild)
    (kept : ObservedStep Tree.observes .receive other original.label original.sorts residual child)
    (continues : RemovesOnPaths subsort peer label sorts admitted leftTree
      (history ++ [⟨.receive, other, original.label, original.sorts⟩]) newChild child) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts admitted leftTree history source residual := by
  let action : Act := ⟨.receive, other, original.label, original.sorts⟩
  let source := Tree.graft (.choice .receive other ⟨original.label, original.sorts, newChild⟩ [])
  have moved : ObservedStep right .receive other original.label original.sorts before original.next :=
    ⟨_, head, .choose (by cases original; exact present)⟩
  refine ⟨source, Prunes.select_head moved pruned, ?_⟩
  intro matched skipped tail leftPath within compared legal walk leftWalk refines
  obtain ⟨out, split, remaining⟩ := Follows.singleton_head Tree.observes_functional (Tree.head_graft _) walk
  cases skipped with
  | nil =>
    have direction := congrArg Action.direction (Path.cons_injective split).1
    cases compared.1.trans direction
  | cons crossed earlier =>
    obtain ⟨sameAction, sameTail⟩ := Path.cons_injective split
    subst crossed
    subst out
    have short : admitted ((history ++ [action]).length + earlier.length) := by
      simpa only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using within
    have shorter := continues short compared (fun prior found => legal prior (List.mem_cons_of_mem _ found)) remaining
      leftWalk (by simpa only [List.append_assoc, List.singleton_append] using refines)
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
    {before after : B} {other : Role} {first kept : Alt} {rest remaining : List Alt}
    {leftTree : T} {history : List Act} {admitted : Nat → Prop} {canDiscard : List Act → B → Prop}
    (next : Alt → B) (different : peer ≠ other)
    (head : right before (.choice .send other first rest))
    (residualHead : right after (.choice .send other (kept.map (fun _ => next kept))
      (remaining.map fun alt => alt.map (fun _ => next alt))))
    (dropped : ∀ alt ∈ first :: rest, alt ∉ kept :: remaining →
      canDiscard (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) alt.next)
    (blocking : ∀ history state, canDiscard history state → valid state →
      ∃ root, Prunes .receive right state root ∧ RejectsOutputMatchWhen subsort peer label sorts admitted leftTree history root)
    (children : ∀ alt ∈ first :: rest, valid alt.next)
    (recurse : ∀ alt ∈ kept :: remaining,
      ∀ {tree}, valid alt.next → Prunes .receive right (next alt) tree →
        ∃ source, Prunes .receive right alt.next source ∧ RemovesOnPaths subsort peer label sorts admitted leftTree
          (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) source tree)
    {residual : T} (pruned : Prunes .receive right after residual) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts admitted leftTree history source residual := by
  classical
  let Advances (alt : Alt) (source : T) : Prop :=
    ∀ {matched : Act} {skipped : List Act} {tail leftPath : Linear},
      admitted ((history ++ [(⟨.send, other, alt.label, alt.sorts⟩ : Act)]).length + skipped.length) →
      (Wanted).Subsort subsort matched → (∀ prior ∈ skipped, (Wanted).CanOvertake prior) →
      Follows Tree.observes source (Path.prepend skipped (.cons matched tail)) →
      Follows Tree.observes leftTree leftPath →
      RefinesSubsort subsort leftPath (Path.prepend (history ++ [⟨.send, other, alt.label, alt.sorts⟩] ++ skipped) tail) →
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
      exact ⟨source, chosen, fun within compared legal path leftWalk refines =>
        ⟨_, moved, follows within compared legal path leftWalk refines⟩⟩
    · obtain ⟨source, prunes, rejects⟩ := blocking _ _ (dropped alt present retained) (children alt present)
      exact ⟨source, prunes, fun within compared legal path leftWalk refines =>
        (rejects within compared legal path leftWalk refines).elim⟩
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
  intro matched skipped tail leftPath within compared legal walk leftWalk refines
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
      intro matched skipped tail leftPath within compared legal walk leftWalk refines
      exact (choice original present).choose_spec.2 within compared legal walk leftWalk refines
    change RefinesSubsort subsort leftPath
      (Path.prepend (history ++ ⟨.send, other, original.label, original.sorts⟩ :: earlier) tail) at refines
    have short : admitted ((history ++ [(⟨.send, other, original.label, original.sorts⟩ : Act)]).length + earlier.length) := by
      simpa only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using within
    obtain ⟨after, moved, afterWalk⟩ := carries short compared (fun prior found => legal prior (List.mem_cons_of_mem _ found)) follows
      leftWalk (by simpa only [List.append_assoc, List.singleton_append] using refines)
    exact FollowTrace.prepend_path (trace := [⟨.send, other, original.label, original.sorts⟩])
      (.cons moved .empty) afterWalk

private theorem SendContextWith.lift_pruning (functional : right.Functional) {valid : B → Prop}
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {before after : B} {tree leftTree : T} {history : List Act} {admitted : Nat → Prop} {canDiscard : List Act → B → Prop}
    (context : SendContextWith subsort right peer label sorts canDiscard history before after)
    (blocking : ∀ history state, canDiscard history state → valid state →
      ∃ root, Prunes .receive right state root ∧ RejectsOutputMatchWhen subsort peer label sorts admitted leftTree history root)
    (validSource : valid before) (pruned : Prunes .receive right after tree) :
    ∃ source, Prunes .receive right before source ∧ RemovesOnPaths subsort peer label sorts admitted leftTree history source tree := by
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
    exact lift_past_output subsort right peer label sorts functional next different exposed residualHead dropped
      blocking (valid_menu right functional progress validSource exposed) ih pruned

/-- The selected send has a match at an admitted position, and its
remaining paths refine after removing that send. -/
def SelectedOutputMatch (admitted : Nat → Prop) (leftTree rightTree : T) : Prop :=
  ∃ (matched : Act) (skipped : List Act) (leftPath rightTail : Linear),
    admitted skipped.length ∧
    (Wanted).Subsort subsort matched ∧
    (∀ prior ∈ skipped, (Wanted).CanOvertake prior) ∧
    Follows Tree.observes rightTree (Path.prepend skipped (.cons matched rightTail)) ∧
    Follows Tree.observes leftTree leftPath ∧ RefinesSubsort subsort leftPath (Path.prepend skipped rightTail)

/-- Cancel the output using only admitted matches. The rejection proof
for each discarded branch needs to consider those positions. -/
theorem SendContextWith.residual_subtype_when {left : Observe Role Label SortName A} {valid : B → Prop}
    {canDiscard : List Act → B → Prop} {admitted : Nat → Prop}
    (functional : right.Functional)
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {next : A} {before after : B}
    (bounded : ∀ leftTree, Prunes .send left next leftTree → ∀ rightTree, Prunes .receive right before rightTree →
      SelectedOutputMatch subsort peer label sorts admitted leftTree rightTree)
    (context : SendContextWith subsort right peer label sorts canDiscard [] before after)
    (blocking : ∀ leftTree, Prunes .send left next leftTree → ∀ history state, canDiscard history state →
      valid state → ∃ root, Prunes .receive right state root ∧
        RejectsOutputMatchWhen subsort peer label sorts admitted leftTree history root)
    (validSource : valid before) :
    AsyncSubSubsort subsort left right next after := by
  intro leftTree leftPrunes rightTree rightPrunes
  obtain ⟨root, prunes, removes⟩ := context.lift_pruning subsort right peer label sorts functional progress
    (blocking leftTree leftPrunes) validSource rightPrunes
  obtain ⟨matched, skipped, leftPath, rightTail, within, compared, legal, followsRight, followsLeft, continues⟩ :=
    bounded leftTree leftPrunes root prunes
  exact ⟨leftPath, Path.prepend skipped rightTail, followsLeft,
    removes (by simpa using within) compared legal followsRight followsLeft continues, continues⟩

/-- A discarded branch is admissible if each SO pruning of the subtype's
continuation admits an SI pruning of that branch whose matching paths
cannot refine it after the recorded prefix. -/
theorem SendContextWith.residual_subtype {left : Observe Role Label SortName A} {valid : B → Prop}
    {canDiscard : List Act → B → Prop}
    (functional : right.Functional)
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source next : A} {before after : B}
    (typed : AsyncSubSubsort subsort left right source before)
    (selected : ObservedStep left .send peer label sorts source next)
    (context : SendContextWith subsort right peer label sorts canDiscard [] before after)
    (blocking : ∀ leftTree, Prunes .send left next leftTree → ∀ history state, canDiscard history state →
      valid state → ∃ root, Prunes .receive right state root ∧ RejectsOutputMatch subsort peer label sorts leftTree history root)
    (validSource : valid before) :
    AsyncSubSubsort subsort left right next after := by
  apply SendContextWith.residual_subtype_when subsort right peer label sorts (admitted := fun _ => True)
    functional progress ?_ context ?_ validSource
  · intro leftTree leftPrunes rightTree rightPrunes
    obtain ⟨p, q, followsLeft, followsRight, sub⟩ := typed _ (Prunes.select_head selected leftPrunes) _ rightPrunes
    obtain ⟨leftTail, rfl, leftWalk⟩ := followsLeft.singleton_head Tree.observes_functional (Tree.head_graft _)
    obtain ⟨matched, skipped, rightTail, rfl, compared, legal, continues⟩ := sub.invert_head subsort
    exact ⟨matched, skipped, leftTail, rightTail, trivial, compared, legal, followsRight, leftWalk, continues⟩
  · intro leftTree leftPrunes history state rejected valid
    obtain ⟨root, prunes, cannot⟩ := blocking leftTree leftPrunes history state rejected valid
    exact ⟨root, prunes, fun _ => cannot⟩

/-- In particular, one may discard an earlier branch whose SI pruning
cannot supply the selected output at all. -/
theorem SendContext.residual_subtype {left : Observe Role Label SortName A} {valid : B → Prop}
    (functional : right.Functional)
    (progress : ∀ state, valid state →
      ∃ head, right state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {source next : A} {before after : B}
    (typed : AsyncSubSubsort subsort left right source before)
    (selected : ObservedStep left .send peer label sorts source next)
    (context : SendContext subsort right peer label sorts before after) (validSource : valid before) :
    AsyncSubSubsort subsort left right next after := by
  apply SendContextWith.residual_subtype subsort right peer label sorts functional progress typed selected context ?_ validSource
  intro _ _ history state absent validState
  obtain ⟨root, pruned, rejects⟩ := OutputContext.blocking_pruning subsort right peer label sorts progress validState absent
  exact ⟨root, pruned, fun compared legal walk _ _ => rejects_path subsort peer label sorts rejects compared legal walk⟩

end Mpst.Scoped.Local.Async
