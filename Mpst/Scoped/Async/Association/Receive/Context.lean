import Mpst.Scoped.Async.Association.Inversion

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "BranchTree" => Tree Role Label SortName
local notation "Alt" => Alternative Label SortName B

variable (right : Observe Role Label SortName B)
variable (peer : Role) (label : Label) (sorts : List SortName)

/-- Consume a receive under a finite prefix of receives from other peers.
Each earlier input branch remains available and contains the same receive. -/
inductive ReceiveContext : B → B → Prop where
  | consume : ObservedStep right .receive peer label sorts before after → ReceiveContext before after
  | earlier {other : Role} {first : Alt} {rest : List Alt} (next : Alt → B) :
      peer ≠ other →
      right before (.choice .receive other first rest) →
      right after (.choice .receive other (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ first :: rest, ReceiveContext alt.next (next alt)) →
      ReceiveContext before after

theorem ReceiveContext.target_step (functional : right.Functional)
    {before after : B} {first : Alt} {rest : List Alt}
    (context : ReceiveContext right peer label sorts before after)
    (head : right before (.choice .receive peer first rest)) :
    (⟨label, sorts, after⟩ : Alt) ∈ first :: rest := by
  cases context with
  | consume step =>
    obtain ⟨_, observed, chosen⟩ := step
    rw [functional observed head] at chosen
    cases chosen with
    | choose offered => exact offered
  | earlier _ different observed _ _ =>
    cases functional observed head
    exact (different rfl).elim

theorem ReceiveContext.earlier_head (functional : right.Functional)
    {before after : B} {other : Role} {first : Alt} {rest : List Alt}
    (context : ReceiveContext right peer label sorts before after)
    (different : peer ≠ other) (head : right before (.choice .receive other first rest)) :
    ∃ next : Alt → B,
      right after (.choice .receive other (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))) ∧
      ∀ alt ∈ first :: rest, ReceiveContext right peer label sorts alt.next (next alt) := by
  cases context with
  | consume step =>
    obtain ⟨_, observed, chosen⟩ := step
    rw [functional observed head] at chosen
    cases chosen
    exact (different rfl).elim
  | earlier next _ observed output children =>
    cases functional observed head
    exact ⟨next, output, children⟩

local notation "Matched" => (Action.mk Direction.receive peer label sorts : Act)

/-- An SI pruning of the residual is obtained by deleting one selected
receive from an SI pruning of the source. The earlier receives are shared. -/
theorem ReceiveContext.lift_pruning (functional : right.Functional) {before after : B} {tree : BranchTree}
    (context : ReceiveContext right peer label sorts before after)
    (residual : Prunes .receive right after tree) :
    ∃ (skipped : List Act) (root cut : BranchTree),
      Prunes .receive right before root ∧
      FollowTrace Tree.observes (skipped ++ [Matched]) root cut ∧
      FollowTrace Tree.observes skipped tree cut ∧
      ∀ action ∈ skipped, action.direction = .receive ∧ peer ≠ action.peer := by
  induction context generalizing tree with
  | consume moved =>
    let full := Tree.graft (.choice .receive peer ⟨label, sorts, tree⟩ [])
    have step : ObservedStep Tree.observes .receive peer label sorts full tree :=
      ⟨_, Tree.head_graft _, .choose List.mem_cons_self⟩
    exact ⟨[], full, tree, Prunes.select_head moved residual, .cons step .empty, .empty, by simp⟩
  | @earlier _ _ other _ _ next different available retains _ ih =>
    obtain ⟨picked, present, child, moved, pruned⟩ := residual.selected_action functional retains
    change picked ∈ (_ :: _).map (fun (alt : Alt) => alt.map (fun _ => next alt)) at present
    obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
    obtain ⟨skipped, root, cut, refPrunes, whole, short, legal⟩ := ih original offered pruned
    let originalStep : ObservedStep right .receive _ original.label original.sorts _ original.next :=
      ⟨_, available, .choose (by cases original; exact offered)⟩
    let full := Tree.graft (.choice .receive other ⟨original.label, original.sorts, root⟩ [])
    have firstStep : ObservedStep Tree.observes .receive other original.label original.sorts full root :=
      ⟨_, Tree.head_graft _, .choose List.mem_cons_self⟩
    refine ⟨⟨.receive, other, original.label, original.sorts⟩ :: skipped, full, cut,
      Prunes.select_head originalStep refPrunes, .cons firstStep whole, .cons moved short, ?_⟩
    intro action member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨rfl, different⟩
    · exact legal action later

variable {subsort : SortName → SortName → Prop} {left : Observe Role Label SortName A}

/-- For every pair of continuation prunings, recover a refinement of
maximal paths after both sides consume the receive. The reference can
perform it under earlier receives from different peers. -/
theorem ReceiveContext.cancel_paths (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    {valid : A → Prop}
    (progress : ∀ state, valid state →
      ∃ head, left state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {reference remaining : B} {source : A}
    {first chosen : Alternative Label SortName A} {rest : List (Alternative Label SortName A)}
    (typed : AsyncSubSubsort subsort left right source reference)
    (validSource : valid source) (sees : left source (.choice .receive peer first rest))
    (distinct : ((first :: rest).map Alternative.label).Nodup)
    (picked : chosen ∈ first :: rest) (sameLabel : chosen.label = label)
    (context : ReceiveContext right peer label sorts reference remaining)
    {leftTree rightTree : BranchTree} (leftPruning : Prunes .send left chosen.next leftTree)
    (rightPruning : Prunes .receive right remaining rightTree) :
    PayloadSubsort subsort sorts chosen.sorts ∧
    ∃ leftTail rightTail, Follows Tree.observes leftTree leftTail ∧ Follows Tree.observes rightTree rightTail ∧
      RefinesSubsort subsort leftTail rightTail := by
  let chosenAction : Act := ⟨.receive, peer, chosen.label, chosen.sorts⟩
  have selected : ObservedStep left .receive peer chosen.label chosen.sorts source chosen.next :=
    ⟨_, sees, .choose (by cases chosen; exact picked)⟩
  obtain ⟨leftRoot, leftRootPrunes, step⟩ :=
    Prunes.prepend_trace leftFunctional progress validSource
      (.cons selected .empty : FollowTrace left [chosenAction] source chosen.next) leftPruning
  obtain ⟨skipped, rightRoot, cut, rightRootPrunes, long, short, legal⟩ :=
    context.lift_pruning right peer label sorts rightFunctional rightPruning
  obtain ⟨firstPath, lastPath, leftPath, rightPath, refinement⟩ :=
    typed _ leftRootPrunes _ rightRootPrunes
  have selectedTrace : ∀ action ∈ skipped ++ [Matched], action.direction = .receive := by
    intro action present
    rcases List.mem_append.mp present with earlier | matched
    · exact (legal action earlier).1
    · obtain rfl := List.mem_singleton.mp matched
      rfl
  obtain ⟨_, tail, _, rfl, followsAfter⟩ := rightRootPrunes.force_prefix long selectedTrace rightPath
  rw [Path.prepend_append] at refinement
  cases step with
  | cons leftStep done =>
    cases done
    obtain ⟨leftHead, rootSeen, rule⟩ := leftRootPrunes.heads
    rw [leftFunctional rootSeen sees] at rule
    generalize rootEq : leftRoot.head = rootHead at rule
    cases rule with
    | retain _ branches =>
      obtain ⟨taken, available, leftTail, rfl, continues⟩ :=
        leftPath.choice_head Tree.observes_functional rootEq
      have earlier : ∀ action ∈ skipped, (⟨.receive, peer, taken.label, taken.sorts⟩ : Act).CanOvertake action :=
        legal
      obtain ⟨compared, refinesAfter⟩ := refinement.consume_at subsort earlier (by simp [Action.CanOvertake])
      have targetLabels := branches.labels ▸ distinct
      obtain ⟨leftObserved, leftSeen, move⟩ := leftStep
      obtain rfl := Tree.observes_functional leftSeen rootEq
      cases move with
      | choose chosenBranch =>
        have same := Alternative.eq_of_label targetLabels available chosenBranch (compared.2.2.1.trans sameLabel.symm)
        cases same
        exact ⟨compared.2.2.2, leftTail, Path.prepend skipped tail,
          continues, short.prepend_path followsAfter, refinesAfter⟩

/-- Receive cancellation preserves residual asynchronous subtyping for
every continuation pruning, including when the reference input is
anticipated across other inputs. -/
theorem ReceiveContext.residual_subtype (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    {valid : A → Prop}
    (progress : ∀ state, valid state →
      ∃ head, left state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {reference remaining : B} {source : A}
    {first chosen : Alternative Label SortName A} {rest : List (Alternative Label SortName A)}
    (typed : AsyncSubSubsort subsort left right source reference)
    (validSource : valid source) (sees : left source (.choice .receive peer first rest))
    (distinct : ((first :: rest).map Alternative.label).Nodup)
    (picked : chosen ∈ first :: rest) (sameLabel : chosen.label = label)
    (context : ReceiveContext right peer label sorts reference remaining) :
    AsyncSubSubsort subsort left right chosen.next remaining :=
  fun _ leftPruning _ rightPruning =>
    (context.cancel_paths right peer label sorts leftFunctional rightFunctional progress typed validSource
      sees distinct picked sameLabel leftPruning rightPruning).2

end Mpst.Scoped.Local.Async
