import Mpst.Scoped.Async.Projection.Half
import Mpst.Scoped.Async.Projection.Soundness
import Mpst.Scoped.Graph.ControlGraph

namespace Mpst.Scoped.Async

open Mpst.Scoped.Local (Head)

variable {n : Nat} {Label SortName : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "E" => Event (Fin n) Label SortName
local notation "L" => Endpoint n Label SortName
local notation "H" => Head (Fin n) Label SortName L

private def HalfSimulates (event : E) (role : Fin n) (before after : G) : Prop :=
  ∀ {localType}, HalfProjects role before localType →
    ∃ next, Updates event role localType next ∧ HalfProjects role after next

private def Keeps (event : E) (role : Fin n) (before after : G) : Prop :=
  role ≠ event.subject → ∀ {localType}, HalfProjects role before localType → HalfProjects role after localType

private theorem HalfSimulates.keeps {event : E} {role : Fin n} {before after : G}
    (simulates : HalfSimulates event role before after) : Keeps event role before after := by
  intro idle localType projected
  obtain ⟨_, update, residual⟩ := simulates projected
  exact update.2 idle ▸ residual

private theorem halfUpdate_unique {event : E} {role : Fin n} {global : G} {before first second : L}
    (compatible : HalfProjects role global before)
    (left : Updates event role before first) (right : Updates event role before second) :
    first = second := by
  by_cases active : role = event.subject
  · exact compatible.deterministic Local.observes_functional
      (Local.observes_step_iff.mpr (left.1 active)) (Local.observes_step_iff.mpr (right.1 active))
  · exact (left.2 active).trans (right.2 active).symm

/-- Step effects preserve branch positions, labels and payloads. -/
private inductive BranchEffect (relates : G → G → Prop) : B → B → Prop where
  | nil : BranchEffect relates .nil .nil
  | cons : relates before after → BranchEffect relates rest more →
      BranchEffect relates (.cons label sorts before rest) (.cons label sorts after more)

private theorem BranchEffect.self {relates : G → G → Prop} (reflexive : ∀ state, relates state state) :
    (branches : B) → BranchEffect relates branches branches
  | .nil => .nil
  | .cons _ _ next rest => .cons (reflexive next) (BranchEffect.self reflexive rest)

private theorem BranchEffect.flip {relates : G → G → Prop} {before after : B}
    (effect : BranchEffect relates before after) : BranchEffect (fun a b => relates b a) after before := by
  induction effect with
  | nil => exact .nil
  | cons same _ ih => exact .cons same ih

private theorem BranchEffect.at_position {relates : G → G → Prop} {before after : B}
    (effect : BranchEffect relates before after) {label : Label} {sorts : List SortName} {next : G} {index : Nat}
    (position : At label sorts next index before) :
    ∃ future, At label sorts future index after ∧ relates next future := by
  induction effect generalizing index with
  | nil => cases position
  | cons same _ ih =>
    cases position with
    | here => exact ⟨_, .here, same⟩
    | there later =>
      obtain ⟨future, atFuture, evolves⟩ := ih later
      exact ⟨future, .there atFuture, evolves⟩

private theorem BranchEffect.menu_match {relates : G → G → Prop} {before after : B}
    (effect : BranchEffect relates before after) : Control.MenuMatches relates after.alternatives before := by
  induction effect with
  | nil => exact .nil
  | cons same _ ih => exact .cons same ih

private theorem BranchEffect.menu {relates : G → G → Prop} {label : Label} {sorts : List SortName}
    {first next : G} {rest more : B} (effect : BranchEffect relates (.cons label sorts first rest) (.cons label sorts next more))
    (direction : Direction) (other : Fin n) :
    Head.Half relates (.choice direction other ⟨label, sorts, first⟩ rest.alternatives)
      (.choice direction other ⟨label, sorts, next⟩ more.alternatives) := by
  obtain ⟨forth, back⟩ := effect.menu_match.same_offers
  cases direction
  · exact .send forth back
  · exact .receive back

private structure SelectedEffect (event : E) (role : Fin n) (index : Nat) (before after : B) : Prop where
  idle : BranchEffect (Keeps event role) before after
  active : ∀ {label sorts next}, At label sorts next index before →
    ∃ future, At label sorts future index after ∧ HalfSimulates event role next future

private theorem SelectedEffect.here {event : E} {role : Fin n} {before after : G}
    {rest : B} {label : Label} {sorts : List SortName} (effect : HalfSimulates event role before after) :
    SelectedEffect event role 0 (.cons label sorts before rest) (.cons label sorts after rest) := by
  refine ⟨.cons effect.keeps (BranchEffect.self (fun _ _ _ compatible => compatible) rest), ?_⟩
  intro _ _ _ atBranch
  cases atBranch
  exact ⟨_, .here, effect⟩

private theorem SelectedEffect.there {event : E} {role : Fin n} {index : Nat} {before after : B}
    {first : G} {label : Label} {sorts : List SortName} (effect : SelectedEffect event role index before after) :
    SelectedEffect event role (index + 1) (.cons label sorts first before) (.cons label sorts first after) := by
  refine ⟨.cons (fun _ _ compatible => compatible) effect.idle, ?_⟩
  intro _ _ _ atBranch
  cases atBranch with
  | there atTail =>
    obtain ⟨future, atFuture, advances⟩ := effect.active atTail
    exact ⟨future, .there atFuture, advances⟩

private theorem half_keep_absent {event : E} {role : Fin n} {before after : G} {localType : L}
    (step : Step event before after) (invisible : ¬ Participates role before)
    (observed : Local.observes localType .end) (unique : ((Head.end : H).alternatives.map Local.Alternative.label).Nodup) :
    Updates event role localType localType ∧ HalfProjects role after localType := by
  obtain ⟨actor, previous⟩ := step.participation role
  have different : role ≠ event.subject := fun same => invisible (same.symm ▸ actor)
  exact ⟨.idle different, Compatible.of_head observed unique (.absent (fun participates => invisible (previous participates)))⟩

private theorem selected_move {role : Fin n} {localType : L} {head : H} {direction : Direction} {other : Fin n}
    {label chosen : Label} {sorts payloads : List SortName} {first next : G} {rest : B} {index : Nat}
    (observed : Local.observes localType head)
    (coverage : Head.Half (fun localType global => HalfProjects role global localType) head
      (.choice direction other ⟨label, sorts, first⟩ rest.alternatives))
    (selected : At chosen payloads next index (.cons label sorts first rest)) :
    ∃ after, Local.Step direction other chosen payloads localType after ∧ HalfProjects role next after := by
  obtain ⟨after, moved, aligned⟩ := coverage.cover_step (.choose selected.alternative_mem)
  exact ⟨after, Local.observes_step_iff.mp ⟨head, observed, moved⟩, aligned⟩

private theorem simulate_half_send {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts : List SortName} {first next : G} {rest : B} {index : Nat}
    (selected : At message.label message.payloads next index (.cons label sorts first rest))
    (step : Step ⟨.send, message⟩ (.branch (.ready (Global.channel message)) label sorts first rest)
      (.branch (.pending (Global.channel message) index) label sorts first rest)) :
    HalfSimulates ⟨.send, message⟩ role (.branch (.ready (Global.channel message)) label sorts first rest)
      (.branch (.pending (Global.channel message) index) label sorts first rest) := by
  intro localType project
  obtain ⟨head, observed, unique, covered⟩ := project.heads
  cases covered with
  | absent invisible => exact ⟨_, half_keep_absent step invisible observed unique⟩
  | visible active menu =>
    cases active with
    | readySend sender =>
      obtain ⟨localNext, moved, residual⟩ := selected_move observed menu selected
      obtain ⟨_, seen, distinct, below⟩ := residual.heads
      have different : role ≠ message.receiver := fun same => message.distinct (sender.symm.trans same)
      exact ⟨localNext, .active sender moved,
        Compatible.of_head seen distinct (.pendingHidden different selected below)⟩
    | readyReceive receiver =>
      have idle : role ≠ message.sender := fun same => message.distinct (same.symm.trans receiver)
      exact ⟨localType, .idle idle, Compatible.of_head observed unique (.visible (.pendingReceive receiver) menu)⟩
  | readyHidden notSender notReceiver all =>
    exact ⟨localType, .idle notSender, Compatible.of_head observed unique (.pendingHidden notReceiver selected (all selected))⟩

private theorem simulate_half_receive {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts : List SortName} {first next : G} {rest : B} {index : Nat}
    (selected : At message.label message.payloads next index (.cons label sorts first rest))
    (step : Step ⟨.receive, message⟩ (.branch (.pending (Global.channel message) index) label sorts first rest) next) :
    HalfSimulates ⟨.receive, message⟩ role (.branch (.pending (Global.channel message) index) label sorts first rest) next := by
  intro localType project
  obtain ⟨head, observed, unique, covered⟩ := project.heads
  cases covered with
  | absent invisible => exact ⟨_, half_keep_absent step invisible observed unique⟩
  | visible active menu =>
    cases active with
    | pendingReceive receiver =>
      obtain ⟨after, moved, residual⟩ := selected_move observed menu selected
      exact ⟨after, .active receiver moved, residual⟩
  | pendingHidden receiver chosen head =>
    obtain ⟨_, _, same⟩ := At.unique chosen selected
    exact ⟨localType, .idle receiver, Compatible.of_head observed unique (same ▸ head)⟩

private theorem simulate_half_under_ready {event : E} {role : Fin n} {channel : Scoped.Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first nextFirst : G} {rest nextRest : B}
    (notSender : event.subject ≠ channel.sender) (notReceiver : event.subject ≠ channel.receiver)
    (firstStep : Step event first nextFirst) (restSteps : StepAll event rest nextRest)
    (firstEffect : HalfSimulates event role first nextFirst)
    (tailEffect : BranchEffect (HalfSimulates event role) rest nextRest) :
    HalfSimulates event role (.branch (.ready channel) label sorts first rest)
      (.branch (.ready channel) label sorts nextFirst nextRest) := by
  intro localType project
  obtain ⟨head, observed, unique, covered⟩ := project.heads
  let effect : BranchEffect (HalfSimulates event role) (.cons label sorts first rest) (.cons label sorts nextFirst nextRest) :=
    .cons firstEffect tailEffect
  cases covered with
  | absent invisible => exact ⟨_, half_keep_absent (.underReady notSender notReceiver firstStep restSteps)
      invisible observed unique⟩
  | visible active menu =>
    have idle : role ≠ event.subject := by
      intro same
      cases active with
      | readySend sender => exact notSender (same.symm.trans sender)
      | readyReceive receiver => exact notReceiver (same.symm.trans receiver)
    have shifted := menu.trans (effect.menu _ _) (fun compatible moves => moves.keeps idle compatible)
    exact ⟨localType, .idle idle, Compatible.of_head observed unique (.visible active shifted)⟩
  | readyHidden sender receiver all =>
    obtain ⟨after, updates, firstResidual⟩ := firstEffect (Compatible.of_head observed unique (all .here))
    obtain ⟨headAfter, seenAfter, distinctAfter, _⟩ := firstResidual.heads
    refine ⟨after, updates, Compatible.of_head seenAfter distinctAfter (.readyHidden sender receiver ?_)⟩
    intro _ _ _ _ position
    obtain ⟨_, prior, step⟩ := effect.flip.at_position position
    obtain ⟨other, updated, projected⟩ := step (Compatible.of_head observed unique (all prior))
    have same := halfUpdate_unique project updates updated
    subst other
    obtain ⟨_, otherView, _, bound⟩ := projected.heads
    obtain rfl := Local.observes_functional seenAfter otherView
    exact bound

private theorem simulate_half_under_pending {event : E} {role : Fin n} {channel : Scoped.Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first nextFirst : G} {rest nextRest : B} {index : Nat}
    (notReceiver : event.subject ≠ channel.receiver)
    (step : Step event (.branch (.pending channel index) label sorts first rest)
      (.branch (.pending channel index) label sorts nextFirst nextRest))
    (effect : SelectedEffect event role index (.cons label sorts first rest) (.cons label sorts nextFirst nextRest)) :
    HalfSimulates event role (.branch (.pending channel index) label sorts first rest)
      (.branch (.pending channel index) label sorts nextFirst nextRest) := by
  intro localType project
  obtain ⟨head, observed, unique, covered⟩ := project.heads
  cases covered with
  | absent invisible => exact ⟨_, half_keep_absent step invisible observed unique⟩
  | visible active menu =>
    have idle : role ≠ event.subject := by
      intro same
      cases active with
      | pendingReceive receiver => exact notReceiver (same.symm.trans receiver)
    have shifted := menu.trans (effect.idle.menu _ _) (fun compatible moves => moves idle compatible)
    exact ⟨localType, .idle idle, Compatible.of_head observed unique (.visible active shifted)⟩
  | pendingHidden receiver position head =>
    obtain ⟨_, later, action⟩ := effect.active position
    obtain ⟨after, updated, projected⟩ := action (Compatible.of_head observed unique head)
    obtain ⟨_, exposed, unique, bound⟩ := projected.heads
    exact ⟨after, updated, Compatible.of_head exposed unique (.pendingHidden receiver later bound)⟩

private theorem simulate_half_endpoint {event : E} {before after : G} (step : Step event before after)
    (role : Fin n) : HalfSimulates event role before after := by
  refine Step.rec
    (motive_1 := fun event before after _ => HalfSimulates event role before after)
    (motive_2 := fun event before after _ => BranchEffect (HalfSimulates event role) before after)
    (motive_3 := fun event index before after _ => SelectedEffect event role index before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intros
    exact simulate_half_send .here .sendHead
  · intro _ _ _ _ _ _ _ selected
    exact simulate_half_send (.there selected) (.sendTail selected)
  · intros
    exact simulate_half_receive .here .receiveHead
  · intro _ _ _ _ _ _ _ selected
    exact simulate_half_receive (.there selected) (.receiveTail selected)
  · intro _ _ _ _ ih _ compatible
    obtain ⟨_, observed, unique, covered⟩ := compatible.heads
    cases covered with
    | absent invisible => exact ih (Compatible.of_head observed unique (.absent (fun seen => invisible (.unfold seen))))
    | unfold unrolled => exact ih (Compatible.of_head observed unique unrolled)
  · intro _ _ _ _ _ _ _ _ sender receiver head rest headEffect restEffect
    exact simulate_half_under_ready sender receiver head rest headEffect restEffect
  · intro _ _ _ _ _ _ _ receiver step effect
    exact simulate_half_under_pending receiver (.underPendingHead receiver step) (.here effect)
  · intro _ _ _ _ _ _ _ _ receiver step effect
    exact simulate_half_under_pending receiver (.underPendingTail receiver step) (.there effect)
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ headEffect restEffect
    exact .cons headEffect restEffect
  · intro _ _ _ _ _ _ _ effect
    exact .here effect
  · intro _ _ _ _ _ _ _ _ effect
    exact .there effect

/-- A global step is simulated by one FIFO step and preserves the
full-merge compatibility of the residual endpoints and queues. -/
theorem half_global_step_to_local {event : E} {before after : G} {source : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration before source) (step : Step event before after) :
    ∃ next, Configuration.step event.toCfsm source next ∧ HalfProjectsConfiguration after next := by
  obtain ⟨nextQueue, queued, queueProjection⟩ := step_projects_queues step aligned.2
  obtain ⟨nextEndpoint, updates, projected⟩ := simulate_half_endpoint step event.subject (aligned.1 event.subject)
  let endpoints : Endpoints n Label SortName := fun role =>
    if role = event.subject then nextEndpoint else source.endpoints role
  let next : Configuration n Label SortName := ⟨endpoints, nextQueue⟩
  refine ⟨next, ⟨?_, ?_, queued⟩, ?_, queueProjection⟩
  · simpa [next, endpoints] using updates.1 rfl
  · intro role different
    have idle : role ≠ event.subject := different
    simp [next, endpoints, idle]
  · intro role
    by_cases active : role = event.subject
    · subst role
      simpa [next, endpoints] using projected
    · have retained := HalfSimulates.keeps (simulate_half_endpoint step role) active (aligned.1 role)
      simpa [next, endpoints, active] using retained

theorem half_global_run_to_local {trace : List E} {before after : G} {source : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration before source) (run : Run Step trace before after) :
    ∃ next, Run Configuration.step (trace.map Event.toCfsm) source next ∧ HalfProjectsConfiguration after next := by
  induction run generalizing source with
  | empty => exact ⟨source, .empty, aligned⟩
  | cons step _ ih =>
    obtain ⟨middle, moved, compatible⟩ := half_global_step_to_local aligned step
    obtain ⟨next, rest, residual⟩ := ih compatible
    exact ⟨next, .cons moved rest, residual⟩

end Mpst.Scoped.Async
