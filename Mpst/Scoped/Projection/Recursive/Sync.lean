import Mpst.Scoped.Projection.Recursive.Algorithm

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type}

namespace Global

variable [DecidableEq Role]

local notation "G" => Scoped.Global Role Label SortName
local notation "L" => Scoped.Local Role Label SortName
local notation "GBranches" => Branches (Channel Role) Label SortName
local notation "LBranches" => Branches (Direction × Role) Label SortName

open Term (distinctLabels)
open Branches (distinctAlternatives)

open Projector

section ScopedSynchronousProjection

variable [DecidableEq Label] [DecidableEq SortName]

local notation "Action" => Communication Role Label SortName

private theorem project_body_branch {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0} {result : L 0}
    (success : projectBody role (.branch channel label sorts first rest) = some result) :
    ∃ head tail, projectBody role first = some head ∧ projectAlternatives role rest = some tail ∧
      projectChoice role channel label sorts head tail = some result := by
  simp only [projectBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at success
  obtain ⟨head, firstRun, tail, restRun, combined⟩ := success
  exact ⟨head, tail, firstRun, restRun, combined⟩

private theorem project_alternatives_aligned (role : Role) :
    ∀ {rest : GBranches 0} {types : LBranches 0},
      projectAlternatives role rest = some types ↔
        Async.BranchProjection (fun global localType => projectBody role global = some localType) rest types
  | .nil, types => by
    constructor
    · intro success
      change some .nil = some types at success
      cases success
      exact .nil
    · intro aligned
      cases aligned
      rfl
  | .cons label sorts first rest, types => by
    constructor
    · intro success
      simp only [projectAlternatives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at success
      obtain ⟨head, firstRun, tail, restRun, rfl⟩ := success
      exact .cons firstRun ((project_alternatives_aligned role).mp restRun)
    · intro aligned
      cases aligned with
      | cons head tail =>
        simp only [projectAlternatives, head, (project_alternatives_aligned role).mpr tail]
        rfl

omit [DecidableEq SortName] in
private theorem selected_valid {l : Label} {args : List SortName} {guard : Type}
    {next : Term guard Label SortName 0} {rest}
    (chosen : Branches.Selects l args next rest)
    (valid : rest.guarded ∧ rest.distinctAlternatives) :
    next.guarded ∧ next.distinctLabels := by
  induction chosen with
  | here =>
    simp only [Branches.guarded_cons, Branches.distinctAlternatives, Bool.and_eq_true] at valid
    exact ⟨valid.1.1, valid.2.1⟩
  | there _ ih =>
    simp only [Branches.guarded_cons, Branches.distinctAlternatives, Bool.and_eq_true] at valid
    exact ih ⟨valid.1.2, valid.2.2⟩

/-- Projecting a closed input and then selecting one branch gives the same
    continuation as projecting that branch on its own, even under recursion. -/
theorem projectRecursive_receiver {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive c.receiver (.branch c l sorts first rest) = some endpoint)
    (unique : endpoint.distinctLabels)
    (pos : Branches.Selects k args next (.cons l sorts first rest)) :
    ∃ b, Local.Step .receive c.sender k args endpoint b ∧
      projectRecursive c.receiver next = some b ∧ b.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice, c.distinct.symm] at choice
  subst endpoint
  have aligned : Async.BranchProjection (fun g t => projectBody c.receiver g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  obtain ⟨b, picked, bodyNext⟩ := aligned.selection pos
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct unique
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  obtain ⟨lg, ld⟩ := selected_valid picked ⟨localGuarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro unique.1.2 unique.2⟩
  refine ⟨b, ?_, ?_, ld⟩
  · cases picked with
    | here => exact .selectHead
    | there sel => exact .selectTail sel
  · simp [projectRecursive, gg, gd, bodyNext, lg]

/-- A projected output comes from a source branch with the same payloads.
    Its continuation is the standalone projection of the chosen branch. -/
theorem projectRecursive_sender {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first : G 0} {rest : GBranches 0} {endpoint b : L 0} {peer}
    (ok : projectRecursive c.sender (.branch c l sorts first rest) = some endpoint)
    (unique : endpoint.distinctLabels)
    (out : Local.Step .send peer k args endpoint b) :
    peer = c.receiver ∧ ∃ next, Branches.Selects k args next (.cons l sorts first rest) ∧
      projectRecursive c.sender next = some b ∧ b.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice] at choice
  subst endpoint
  have aligned : Async.BranchProjection (fun g t => projectBody c.sender g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  have pair : peer = c.receiver ∧ Branches.Selects k args b (.cons l sorts head tail) := by
    cases out with
    | selectHead => exact ⟨rfl, .here⟩
    | selectTail sel => exact ⟨rfl, .there sel⟩
  obtain ⟨next, pos, bodyNext⟩ := aligned.symm.selection pair.2
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct unique
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  obtain ⟨lg, ld⟩ := selected_valid pair.2 ⟨localGuarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro unique.1.2 unique.2⟩
  exact ⟨pair.1, next, pos, by simp [projectRecursive, gg, gd, bodyNext, lg], ld⟩

theorem projectRecursive_output_ready {c : Channel Role} {l : Label} {sorts : List SortName}
    {first : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive c.sender (.branch c l sorts first rest) = some endpoint) :
    ∃ b, Local.Step .send c.receiver l sorts endpoint b := by
  obtain ⟨_, body, _⟩ := projectRecursive_success ok
  obtain ⟨_, _, _, _, choice⟩ := project_body_branch body
  simp [projectChoice] at choice
  subst endpoint
  exact ⟨_, .selectHead⟩

private theorem same_selected {l k : Label} {args sorts : List SortName}
    {head next : L 0} {tail : LBranches 0}
    (same : allSame head tail) (sel : Branches.Selects k args next (.cons l sorts head tail)) :
    next = head := by
  cases sel with
  | here => rfl
  | there rest =>
    induction rest with
    | here => simp [allSame] at same; exact same.1.symm
    | there _ ih => simp [allSame] at same; exact ih same.2

theorem projectRecursive_idle {role : Role} {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive role (.branch c l sorts first rest) = some endpoint)
    (other : role ≠ c.sender) (idle : role ≠ c.receiver)
    (pos : Branches.Selects k args next (.cons l sorts first rest)) :
    projectRecursive role next = some endpoint := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice, other, idle] at choice
  have aligned : Async.BranchProjection (fun g t => projectBody role g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  obtain ⟨_, picked, bodyNext⟩ := aligned.selection pos
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  rw [same_selected choice.1 picked, choice.2] at bodyNext
  simp [projectRecursive, gg, gd, bodyNext, localGuarded]

private theorem project_body_choice_of_aligned {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0}
    {head : L 0} {tail : LBranches 0} {result : L 0}
    (firstRun : projectBody role first = some head)
    (tailRun : Async.BranchProjection (fun global localType => projectBody role global = some localType) rest tail)
    (combined : projectChoice role channel label sorts head tail = some result) :
    projectBody role (.branch channel label sorts first rest) = some result := by
  rw [projectBody, firstRun, (project_alternatives_aligned role).mpr tailRun]
  exact combined

mutual
  private theorem finite_body_labels (role : Role) :
      ∀ (global : G 0) {localType : L 0}, global.recursionFree → global.distinctLabels →
        projectBody role global = some localType → localType.recursionFree ∧ localType.distinctLabels
    | .end, _, _, _, success => by cases success; exact ⟨rfl, rfl⟩
    | .mu _, _, finite, _, _ => by cases finite
    | .var index, _, _, _, _ => index.elim0
    | .branch channel label sorts first rest, _, finite, valid, success => by
      obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch success
      obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
      simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨labels, firstValid⟩, restValid⟩ := valid
      have headValid := finite_body_labels role first firstFinite firstValid firstRun
      have tailValid := finite_alternative_labels role rest restFinite restValid ((project_alternatives_aligned role).mp restRun)
      have labelsMatch := ((project_alternatives_aligned role).mp restRun).labels
      have visible (guard : Direction × Role) :
          (Term.branch guard label sorts head tail).recursionFree ∧
            (Term.branch guard label sorts head tail).distinctLabels := by
        simp only [Term.recursionFree, Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq, ← labelsMatch]
        exact ⟨⟨headValid.1, tailValid.1⟩, ⟨⟨labels, headValid.2⟩, tailValid.2⟩⟩
      unfold projectChoice at combined
      split at combined
      · cases combined
        exact visible _
      · split at combined
        · cases combined
          exact visible _
        · split at combined
          · cases combined
            exact headValid
          · cases combined

  private theorem finite_alternative_labels (role : Role) :
      ∀ (rest : GBranches 0) {types : LBranches 0}, rest.recursionFree → rest.distinctAlternatives →
        Async.BranchProjection (fun global localType => projectBody role global = some localType) rest types →
        types.recursionFree ∧ types.distinctAlternatives
    | .nil, _, _, _, relation => by cases relation; exact ⟨rfl, rfl⟩
    | .cons _ _ first rest, _, finite, valid, relation => by
      cases relation with
      | cons head tail =>
        obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
        obtain ⟨firstDistinct, restDistinct⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨headFinite, headValid⟩ := finite_body_labels role first firstFinite firstDistinct head
        obtain ⟨tailFinite, tailValid⟩ := finite_alternative_labels role rest restFinite restDistinct tail
        exact ⟨Bool.and_eq_true_iff.mpr ⟨headFinite, tailFinite⟩,
          Bool.and_eq_true_iff.mpr ⟨headValid, tailValid⟩⟩
end

private theorem allSame_select {common next : L 0} {label : Label} {sorts : List SortName}
    {rest : LBranches 0} (same : allSame common rest) (selected : rest.Selects label sorts next) :
    next = common := by
  induction selected with
  | here => exact ((Bool.and_eq_true_iff.mp same).1 |> of_decide_eq_true).symm
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp same).2

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem selected_step {direction : Direction} {peer : Role} {label firstLabel : Label}
    {sorts firstSorts : List SortName} {first next : L 0} {rest : LBranches 0}
    (selected : (Branches.cons firstLabel firstSorts first rest).Selects label sorts next) :
    Local.Step direction peer label sorts (.branch (direction, peer) firstLabel firstSorts first rest) next :=
  (Local.HeadStep.select selected).step

omit [DecidableEq SortName] in
private theorem endpoint_move_unique (action : Action) (role : Role) {type first second : L 0}
    (finite : type.recursionFree) (valid : type.distinctLabels)
    (left : Local.RendezvousAt action role type first) (right : Local.RendezvousAt action role type second) :
    first = second := by
  have unique {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
      (step : Local.Step direction peer label sorts type first)
      (other : Local.Step direction peer label sorts type second) : first = second := by
    cases type with
    | «end» => cases step
    | var index => exact index.elim0
    | mu => cases finite
    | branch guard label payloads first rest =>
      obtain ⟨direction, peer⟩ := guard
      have chosen := ((Local.Exposes.step_iff .branch).mp step).choice_of_branch.2.2
      have selected := ((Local.Exposes.step_iff .branch).mp other).choice_of_branch.2.2
      simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact chosen.unique selected valid.1.1
  by_cases sender : role = action.sender
  · exact unique (by simpa only [Local.RendezvousAt, ite_eq_left sender] using left)
      (by simpa only [Local.RendezvousAt, ite_eq_left sender] using right)
  · by_cases receiver : role = action.receiver
    · exact unique (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using left)
        (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using right)
    · simp only [Local.RendezvousAt, ite_eq_right sender, ite_eq_right receiver] at left right
      exact left.trans right.symm

private theorem project_selection {action : Action} {role : Role} {label : Label} {sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {result : L 0}
    (selected : (Branches.cons label sorts first rest).Selects action.label action.payloads next)
    (projected : projectBody role (.branch (channel action) label sorts first rest) = some result) :
    ∃ output, projectBody role next = some output ∧ Local.RendezvousAt action role result output := by
  obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch projected
  have aligned := Async.BranchProjection.cons (label := label) (sorts := sorts) firstRun
    ((project_alternatives_aligned role).mp restRun)
  obtain ⟨output, chosen, residual⟩ := aligned.selection selected
  refine ⟨output, residual, ?_⟩
  by_cases sender : role = action.sender
  · simp only [projectChoice, channel, sender, ite_true, Option.some.injEq] at combined
    exact combined ▸ (by simpa only [Local.RendezvousAt, ite_eq_left sender] using
      (selected_step (direction := .send) (peer := action.receiver) chosen))
  · by_cases receiver : role = action.receiver
    · rw [projectChoice, channel, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq] at combined
      exact combined ▸ (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using
        (selected_step (direction := .receive) (peer := action.sender) chosen))
    · simp only [projectChoice, channel, sender, receiver, ite_false] at combined
      split at combined
      · rename_i same
        simp only [Option.some.injEq] at combined
        rw [← combined, Local.RendezvousAt, ite_eq_right sender, ite_eq_right receiver]
        cases chosen with
        | here => rfl
        | there later => exact allSame_select same later
      · cases combined

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem idle_alternatives {action : Action} {role : Role} {first after : LBranches 0}
    (otherSender : role ≠ action.sender) (otherReceiver : role ≠ action.receiver)
    (updates : Async.BranchProjection (Local.RendezvousAt action role) first after) :
    after = first := by
  induction updates with
  | nil => rfl
  | cons head _ ih =>
    simp only [Local.RendezvousAt, ite_eq_right otherSender, ite_eq_right otherReceiver] at head
    rw [head, ih]

private theorem allSame_after_rendezvous {action : Action} {role : Role} {first after : L 0}
    {rest output : LBranches 0} (finite : first.recursionFree) (valid : first.distinctLabels)
    (before : allSame first rest) (move : Local.RendezvousAt action role first after)
    (updates : Async.BranchProjection (Local.RendezvousAt action role) rest output) :
    allSame after output := by
  induction updates with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨same, remaining⟩ := Bool.and_eq_true_iff.mp before
    have equal : _ = first := (of_decide_eq_true same).symm
    have sameAfter := endpoint_move_unique action role finite valid move (equal ▸ head)
    simp only [allSame, ← sameAfter, decide_true, Bool.true_and]
    exact ih remaining

private theorem project_commute {action : Action} {role : Role} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {next : G 0} {nextRest : GBranches 0}
    {head headAfter result : L 0} {tail tailAfter : LBranches 0}
    (disjoint : action.Disjoint guard.sender guard.receiver)
    (finite : head.recursionFree) (valid : head.distinctLabels)
    (combined : projectChoice role guard label sorts head tail = some result)
    (headRun : projectBody role next = some headAfter)
    (tailRun : projectAlternatives role nextRest = some tailAfter)
    (headStep : Local.RendezvousAt action role head headAfter)
    (tailSteps : Async.BranchProjection (Local.RendezvousAt action role) tail tailAfter) :
    ∃ output, projectBody role (.branch guard label sorts next nextRest) = some output ∧
      Local.RendezvousAt action role result output := by
  have build {output : L 0} (choice : projectChoice role guard label sorts headAfter tailAfter = some output) :=
    project_body_choice_of_aligned headRun ((project_alternatives_aligned role).mp tailRun) choice
  have idle (notSender : role ≠ action.sender) (notReceiver : role ≠ action.receiver) :
      ∃ output, projectBody role (.branch guard label sorts next nextRest) = some output ∧
        Local.RendezvousAt action role result output := by
    have sameHead : headAfter = head := by
      simpa only [Local.RendezvousAt, ite_eq_right notSender, ite_eq_right notReceiver] using headStep
    rw [sameHead, idle_alternatives notSender notReceiver tailSteps] at build
    exact ⟨_, build combined, by simp [Local.RendezvousAt, notSender, notReceiver]⟩
  rcases disjoint with ⟨sendFirst, sendSecond, receiveFirst, receiveSecond⟩
  by_cases sender : role = guard.sender
  · exact idle (sender ▸ sendFirst.symm) (sender ▸ receiveFirst.symm)
  · by_cases receiver : role = guard.receiver
    · exact idle (receiver ▸ sendSecond.symm) (receiver ▸ receiveSecond.symm)
    · simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver] at combined
      split at combined
      · rename_i same
        have sameAfter := allSame_after_rendezvous finite valid same headStep tailSteps
        refine ⟨headAfter, build ?_, (Option.some.inj combined) ▸ headStep⟩
        simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver, sameAfter, ite_true]
      · cases combined

private theorem project_step_body (role : Role) {action : Action} {before after : G 0}
    (step : Step action before after) (finite : before.recursionFree) (valid : before.distinctLabels)
    {result : L 0} (projected : projectBody role before = some result) :
    ∃ output, projectBody role after = some output ∧ Local.RendezvousAt action role result output := by
  revert finite valid result
  refine Step.rec
    (motive_1 := fun before after _ => before.recursionFree → before.distinctLabels →
      ∀ {result}, projectBody role before = some result →
        ∃ output, projectBody role after = some output ∧ Local.RendezvousAt action role result output)
    (motive_2 := fun before after _ => before.recursionFree → before.distinctAlternatives →
      ∀ {result}, projectAlternatives role before = some result →
        ∃ output, projectAlternatives role after = some output ∧
          Async.BranchProjection (Local.RendezvousAt action role) result output)
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ _ _ projected
    exact project_selection .here projected
  · intro _ _ _ _ _ chosen _ _ _ projected
    exact project_selection (.there chosen) projected
  · intro _ _ _ _ finite
    cases finite
  · intro _ _ _ _ _ _ _ independent _ _ head tail finite valid _ projected
    obtain ⟨headType, tailTypes, headRun, tailRun, combined⟩ := project_body_branch projected
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    obtain ⟨headLabels, tailLabels⟩ := Bool.and_eq_true_iff.mp valid
    have firstValid := (Bool.and_eq_true_iff.mp headLabels).2
    obtain ⟨_, headAfter, headStep⟩ := head headFinite firstValid headRun
    obtain ⟨_, tailAfter, tailSteps⟩ := tail tailFinite tailLabels tailRun
    obtain ⟨finite, valid⟩ := finite_body_labels role _ headFinite firstValid headRun
    exact project_commute independent finite valid combined headAfter tailAfter headStep tailSteps
  · intro _ _ _ result
    cases result
    exact ⟨_, rfl, .nil⟩
  · intro _ _ _ _ _ _ _ _ head tail finite valid _ projected
    have aligned := (project_alternatives_aligned role).mp projected
    cases aligned with
    | cons firstRun restRun =>
      obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨headValid, tailValid⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨_, newHead, movedHead⟩ := head headFinite headValid firstRun
      obtain ⟨_, newTail, movedTail⟩ := tail tailFinite tailValid ((project_alternatives_aligned role).mpr restRun)
      exact ⟨_, (project_alternatives_aligned role).mpr (.cons newHead ((project_alternatives_aligned role).mp newTail)),
        .cons movedHead movedTail⟩

private def ProjectionReady (role : Role) (direction : Direction) (peer : Role) (action : Action) (global : G 0) : Prop :=
  ∃ type next, projectBody role global = some type ∧ Local.Step direction peer action.label action.payloads type next

private theorem ready_at_choice {role peer : Role} {direction : Direction} {action : Action} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0}
    (ready : ProjectionReady role direction peer action (.branch guard label sorts first rest)) :
    (((direction = .send ∧ role = guard.sender ∧ peer = guard.receiver) ∨
        (direction = .receive ∧ role = guard.receiver ∧ peer = guard.sender)) ∧
      ∃ next, (Branches.cons label sorts first rest).Selects action.label action.payloads next) ∨
    (role ≠ guard.sender ∧ role ≠ guard.receiver ∧ ProjectionReady role direction peer action first ∧
      ∀ {other payloads next}, rest.Selects other payloads next → ProjectionReady role direction peer action next) := by
  obtain ⟨type, next, projected, move⟩ := ready
  obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch projected
  have aligned := (project_alternatives_aligned role).mp restRun
  by_cases sender : role = guard.sender
  · simp only [projectChoice, ite_eq_left sender, Option.some.injEq] at combined
    subst type
    obtain ⟨kind, target, selected⟩ := ((Local.Exposes.step_iff .branch).mp move).choice_of_branch
    obtain ⟨after, chosen, _⟩ := (Async.BranchProjection.cons firstRun aligned).symm.selection selected
    exact .inl ⟨.inl ⟨kind, sender, target⟩, after, chosen⟩
  · by_cases receiver : role = guard.receiver
    · simp only [projectChoice, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq] at combined
      subst type
      obtain ⟨kind, target, selected⟩ := ((Local.Exposes.step_iff .branch).mp move).choice_of_branch
      obtain ⟨after, chosen, _⟩ := (Async.BranchProjection.cons firstRun aligned).symm.selection selected
      exact .inl ⟨.inr ⟨kind, receiver, target⟩, after, chosen⟩
    · simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver] at combined
      split at combined
      · rename_i same
        cases combined
        refine .inr ⟨sender, receiver, ⟨_, _, firstRun, move⟩, ?_⟩
        intro _ _ _ selected
        obtain ⟨after, chosen, residual⟩ := aligned.selection selected
        rw [allSame_select same chosen] at residual
        exact ⟨_, _, residual, move⟩
      · cases combined

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem step_of_selection {action : Action} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {first next : G 0} {rest : GBranches 0}
    (sender : action.sender = guard.sender) (receiver : action.receiver = guard.receiver)
    (selected : (Branches.cons label sorts first rest).Selects action.label action.payloads next) :
    Step action (.branch guard label sorts first rest) next := by
  have same : guard = channel action := by
    cases guard
    simp only at sender receiver
    subst_vars
    rfl
  rw [same]
  cases selected with
  | here => exact .selectHead
  | there tail => exact .selectTail tail

mutual
  private theorem step_of_projected_ready (action : Action) :
      ∀ (global : G 0), global.recursionFree →
        ProjectionReady action.sender .send action.receiver action global →
        ProjectionReady action.receiver .receive action.sender action global →
        ∃ next, Step action global next
    | .end, _, out, _ => by
      obtain ⟨type, _, projected, move⟩ := out
      change some .end = some type at projected
      cases projected
      cases move
    | .mu _, finite, _, _ => by cases finite
    | .var index, _, _, _ => index.elim0
    | .branch guard label sorts first rest, finite, out, input => by
      rcases ready_at_choice out with ⟨visible, next, selected⟩ | ⟨sendFirst, sendSecond, outHead, outTail⟩
      · rcases visible with ⟨_, sender, receiver⟩ | ⟨impossible, _⟩
        · exact ⟨next, step_of_selection sender receiver selected⟩
        · cases impossible
      · rcases ready_at_choice input with ⟨visible, next, selected⟩ |
          ⟨receiveFirst, receiveSecond, inputHead, inputTail⟩
        · rcases visible with ⟨impossible, _⟩ | ⟨_, receiver, sender⟩
          · cases impossible
          · exact ⟨next, step_of_selection sender receiver selected⟩
        · obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
          obtain ⟨nextFirst, head⟩ := step_of_projected_ready action first headFinite outHead inputHead
          obtain ⟨nextRest, tail⟩ := steps_of_projected_ready action rest tailFinite outTail inputTail
          exact ⟨_, .commute ⟨sendFirst, sendSecond, receiveFirst, receiveSecond⟩ head tail⟩

  private theorem steps_of_projected_ready (action : Action) :
      ∀ (rest : GBranches 0), rest.recursionFree →
        (∀ {label sorts next}, rest.Selects label sorts next →
          ProjectionReady action.sender .send action.receiver action next) →
        (∀ {label sorts next}, rest.Selects label sorts next →
          ProjectionReady action.receiver .receive action.sender action next) →
        ∃ next, StepAlternatives action rest next
    | .nil, _, _, _ => ⟨_, .nil⟩
    | .cons _ _ first rest, finite, out, input => by
      obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨_, head⟩ := step_of_projected_ready action first headFinite (out .here) (input .here)
      obtain ⟨_, tail⟩ := steps_of_projected_ready action rest tailFinite
        (fun selected => out (.there selected)) (fun selected => input (.there selected))
      exact ⟨_, .cons head tail⟩
end

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem selects_finite_labels {label : Label} {sorts : List SortName}
    {rest : GBranches 0} {next : G 0} (selected : rest.Selects label sorts next)
    (finite : rest.recursionFree) (valid : rest.distinctAlternatives) : next.recursionFree ∧ next.distinctLabels := by
  induction selected with
  | here => exact ⟨(Bool.and_eq_true_iff.mp finite).1, (Bool.and_eq_true_iff.mp valid).1⟩
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp finite).2 (Bool.and_eq_true_iff.mp valid).2

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem step_preserves_finite_labels {action : Action} {before after : G 0}
    (step : Step action before after) (finite : before.recursionFree) (valid : before.distinctLabels) :
    after.recursionFree ∧ after.distinctLabels := by
  revert finite valid
  refine Step.rec
    (motive_1 := fun before after _ => before.recursionFree → before.distinctLabels →
      after.recursionFree ∧ after.distinctLabels)
    (motive_2 := fun before after _ => before.recursionFree → before.distinctAlternatives →
      after.recursionFree ∧ after.distinctAlternatives ∧ before.labels = after.labels)
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ finite valid
    exact ⟨(Bool.and_eq_true_iff.mp finite).1, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2⟩
  · intro _ _ _ _ _ selected finite valid
    exact selects_finite_labels selected (Bool.and_eq_true_iff.mp finite).2 (Bool.and_eq_true_iff.mp valid).2
  · intro _ _ _ _ finite
    cases finite
  · intro _ _ _ _ _ _ _ _ _ _ head tail finite valid
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨labels, headLabels⟩, tailLabels⟩ := valid
    obtain ⟨newHeadFinite, newHeadLabels⟩ := head headFinite headLabels
    obtain ⟨newTailFinite, newTailLabels, same⟩ := tail tailFinite tailLabels
    simp only [Term.recursionFree, Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq, ← same]
    exact ⟨⟨newHeadFinite, newTailFinite⟩, ⟨⟨labels, newHeadLabels⟩, newTailLabels⟩⟩
  · intro _ _
    exact ⟨rfl, rfl, rfl⟩
  · intro _ _ _ _ _ _ _ _ head tail finite valid
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    obtain ⟨headLabels, tailLabels⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨newHeadFinite, newHeadLabels⟩ := head headFinite headLabels
    obtain ⟨newTailFinite, newTailLabels, same⟩ := tail tailFinite tailLabels
    exact ⟨Bool.and_eq_true_iff.mpr ⟨newHeadFinite, newTailFinite⟩,
      Bool.and_eq_true_iff.mpr ⟨newHeadLabels, newTailLabels⟩, by simp only [Branches.labels, same]⟩

/-- On recursion-free terms, synchronous global steps and rendezvous
between the plain projections agree on the action and residual endpoints. -/
theorem projectRecursive_step_iff {action : Action} {global : G 0} {initial after : Role → L 0}
    (finite : global.recursionFree)
    (projected : ∀ role, projectRecursive role global = some (initial role)) :
    Local.ConfigStep action initial after ↔
      ∃ next, Step action global next ∧ ∀ role, projectRecursive role next = some (after role) := by
  classical
  have valid := (projectRecursive_success (projected action.sender)).1
  have projectedBody (role : Role) := (projectRecursive_success (projected role)).2.1
  have sound : ∀ {next}, Step action global next →
      ∃ final, (∀ role, projectRecursive role next = some (final role)) ∧ Local.ConfigStep action initial final := by
    intro next step
    have results (role : Role) := project_step_body role step finite valid (projectedBody role)
    let final role := (results role).choose
    have checked role := (results role).choose_spec
    have ⟨nextFinite, nextValid⟩ := step_preserves_finite_labels step finite valid
    refine ⟨final, ?_, fun role => (checked role).2⟩
    intro role
    have guarded := Term.recursionFree_guarded (finite_body_labels role next nextFinite nextValid (checked role).1).1
    have accepted : (next.guarded && next.distinctLabels) = true :=
      Bool.and_eq_true_iff.mpr ⟨Term.recursionFree_guarded nextFinite, nextValid⟩
    rw [projectRecursive, accepted]
    change (do
      let selected ← projectBody role next
      if selected.guarded then some selected else none) = some (final role)
    rw [show projectBody role next = some (final role) from (checked role).1]
    exact ite_eq_left guarded
  constructor
  · intro localMove
    have sender := localMove action.sender
    have receiver := localMove action.receiver
    simp only [Local.RendezvousAt, ite_true] at sender
    simp only [Local.RendezvousAt, ite_eq_right action.distinct.symm, ite_true] at receiver
    obtain ⟨next, step⟩ := step_of_projected_ready action global finite
      ⟨_, _, projectedBody action.sender, sender⟩ ⟨_, _, projectedBody action.receiver, receiver⟩
    obtain ⟨final, finalProjects, moves⟩ := sound step
    have same : final = after := by
      funext role
      obtain ⟨finite, valid⟩ := finite_body_labels role global finite valid (projectedBody role)
      exact endpoint_move_unique action role finite valid (moves role) (localMove role)
    exact ⟨next, step, same ▸ finalProjects⟩
  · rintro ⟨next, step, target⟩
    obtain ⟨final, finalProjects, moves⟩ := sound step
    have same : final = after := funext fun role => Option.some.inj ((finalProjects role).symm.trans (target role))
    exact same ▸ moves

end ScopedSynchronousProjection

end Global

end Mpst.Scoped
