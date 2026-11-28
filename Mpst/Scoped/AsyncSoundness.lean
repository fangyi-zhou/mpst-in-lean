import Mpst.Scoped.AsyncEndpointProjection

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "GS" => Alternatives (Fin n) Label SortName 0
local notation "E" => Event (Fin n) Label SortName
local notation "L" => Endpoint n Label SortName
local notation "LS" => Branches (Direction × Fin n) Label SortName 0
local notation "ProjectsAll" => BranchProjection

private def Updates (event : E) (role : Fin n) (before after : L) : Prop :=
  (role = event.subject → EndpointStep event.toCfsm before after) ∧
  (role ≠ event.subject → after = before)

private theorem Updates.active {event : E} {role : Fin n} {before after : L}
    (same : role = event.subject) (move : EndpointStep event.toCfsm before after) :
    Updates event role before after :=
  ⟨fun _ => move, fun different => (different same).elim⟩

private theorem Updates.idle {event : E} {role : Fin n} {before : L}
    (different : role ≠ event.subject) : Updates event role before before :=
  ⟨fun same => (different same).elim, fun _ => rfl⟩

private theorem Updates.unique {event : E} {role : Fin n} {global : G} {before first second : L}
    (projected : Projects role global before)
    (left : Updates event role before first) (right : Updates event role before second) :
    first = second := by
  by_cases h : role = event.subject
  · exact projected.deterministic (left.1 h) (right.1 h)
  · exact (left.2 h).trans (right.2 h).symm

private def Simulates (event : E) (role : Fin n) (before after : G) : Prop :=
  ∀ {localType}, Projects role before localType → ∃ next,
    Updates event role localType next ∧ Projects role after next

private def KeepsInactive (event : E) (role : Fin n) (before after : GS) : Prop :=
  ∀ {localTypes : LS}, role ≠ event.subject →
    ProjectsAll (Projects role) before localTypes → ProjectsAll (Projects role) after localTypes

private theorem Simulates.keeps {event : E} {role : Fin n} {before after : G} {localType : L}
    (simulates : Simulates event role before after) (different : role ≠ event.subject)
    (projected : Projects role before localType) : Projects role after localType := by
  obtain ⟨next, update, nextProjected⟩ := simulates projected
  exact update.2 different ▸ nextProjected

private theorem KeepsInactive.cons {event : E} {role : Fin n} {before after : G}
    {rest nextRest : GS} {label : Label} {sorts : List SortName}
    (head : Simulates event role before after) (tail : KeepsInactive event role rest nextRest) :
    KeepsInactive event role (.cons label sorts before rest) (.cons label sorts after nextRest) := by
  intro localTypes different projected
  cases projected with
  | cons first rest => exact .cons (head.keeps different first) (tail different rest)

private def AllEffect (event : E) (role : Fin n) (before after : GS) : Prop :=
  KeepsInactive event role before after ∧
  (∀ {label sorts next index}, At label sorts next index after →
    ∃ previous, At label sorts previous index before ∧ Simulates event role previous next)

private theorem AllEffect.cons {event : E} {role : Fin n} {before after : G}
    {rest nextRest : GS} {label : Label} {sorts : List SortName}
    (head : Simulates event role before after) (tail : AllEffect event role rest nextRest) :
    AllEffect event role (.cons label sorts before rest) (.cons label sorts after nextRest) := by
  refine ⟨KeepsInactive.cons head tail.1, ?_⟩
  intro _ _ _ _ selected
  cases selected with
  | here => exact ⟨_, .here, head⟩
  | there pos =>
    obtain ⟨_, beforePos, simulates⟩ := tail.2 pos
    exact ⟨_, .there beforePos, simulates⟩

private def SelectedEffect (event : E) (role : Fin n) (index : Nat) (before after : GS) : Prop :=
  KeepsInactive event role before after ∧
  (∀ {label sorts previous}, At label sorts previous index before →
    ∃ next, At label sorts next index after ∧ Simulates event role previous next)

private theorem SelectedEffect.here {event : E} {role : Fin n} {before after : G}
    {rest : GS} {label : Label} {sorts : List SortName}
    (selected : Simulates event role before after) :
    SelectedEffect event role 0 (.cons label sorts before rest) (.cons label sorts after rest) := by
  refine ⟨KeepsInactive.cons selected (fun _ p => p), ?_⟩
  intro _ _ _ pos
  cases pos
  exact ⟨_, .here, selected⟩

private theorem SelectedEffect.there {event : E} {role : Fin n} {rest nextRest : GS}
    {label : Label} {sorts : List SortName} {index : Nat} {first : G}
    (selected : SelectedEffect event role index rest nextRest) :
    SelectedEffect event role (index + 1) (.cons label sorts first rest) (.cons label sorts first nextRest) := by
  refine ⟨?_, ?_⟩
  · intro localTypes different projected
    cases projected with
    | cons head tail => exact .cons head (selected.1 different tail)
  · intro _ _ _ atBefore
    cases atBefore with
    | there pos =>
      obtain ⟨_, afterPos, simulates⟩ := selected.2 pos
      exact ⟨_, .there afterPos, simulates⟩

private theorem keep_absent {event : E} {role : Fin n} {before after : G} {localType : L}
    (step : Step event before after) (invisible : ¬ Participates role before)
    (exposed : Local.Exposes localType .end) :
    Updates event role localType localType ∧ Projects role after localType := by
  obtain ⟨actor, previous⟩ := step.participation role
  have different : role ≠ event.subject := fun same => invisible (same.symm ▸ actor)
  exact ⟨.idle different, (HeadProjection.absent (fun found => invisible (previous found))).projects exposed⟩

private theorem simulate_send {a : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts : List SortName} {first next : G} {rest : GS} {index : Nat}
    (selected : At a.label a.payloads next index (.cons label sorts first rest))
    (step : Step ⟨.send, a⟩ (.branch (.ready (Global.channel a)) label sorts first rest)
      (.branch (.pending (Global.channel a) index) label sorts first rest)) :
    Simulates ⟨.send, a⟩ role (.branch (.ready (Global.channel a)) label sorts first rest)
      (.branch (.pending (Global.channel a) index) label sorts first rest) := by
  intro _ project
  obtain ⟨_, exposed, head⟩ := project.exposes
  cases head with
  | absent invisible => exact ⟨_, keep_absent step invisible exposed⟩
  | readySend sender _ branches =>
    obtain ⟨_, choice, residual⟩ := branches.at selected
    obtain ⟨_, residualExposure, residualHead⟩ := residual.exposes
    have different : role ≠ a.receiver := fun same => a.distinct (sender.symm.trans same)
    exact ⟨_, .active sender (exposed.step (.select choice)),
      (HeadProjection.pendingHidden different selected residualHead).projects residualExposure⟩
  | readyReceive receiver distinct branches =>
    have different : role ≠ a.sender := fun same => a.distinct (same.symm.trans receiver)
    exact ⟨_, .idle different, (HeadProjection.pendingReceive receiver distinct branches).projects exposed⟩
  | readyHidden sender receiver all =>
    exact ⟨_, .idle sender, (HeadProjection.pendingHidden receiver selected (all selected)).projects exposed⟩

private theorem simulate_receive {a : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts : List SortName} {first next : G} {rest : GS} {index : Nat}
    (selected : At a.label a.payloads next index (.cons label sorts first rest))
    (step : Step ⟨.receive, a⟩ (.branch (.pending (Global.channel a) index) label sorts first rest) next) :
    Simulates ⟨.receive, a⟩ role (.branch (.pending (Global.channel a) index) label sorts first rest) next := by
  intro _ project
  obtain ⟨_, exposed, head⟩ := project.exposes
  cases head with
  | absent invisible => exact ⟨_, keep_absent step invisible exposed⟩
  | pendingReceive receiver _ branches =>
    obtain ⟨_, choice, residual⟩ := branches.at selected
    exact ⟨_, .active receiver (exposed.step (.select choice)), residual⟩
  | pendingHidden receiver pos head =>
    obtain ⟨_, _, same⟩ := At.unique pos selected
    exact ⟨_, .idle receiver, (same ▸ head).projects exposed⟩

private theorem simulate_under_ready {event : E} {role : Fin n} {channel : Scoped.Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first nextFirst : G} {rest nextRest : GS}
    (differentSender : event.subject ≠ channel.sender) (differentReceiver : event.subject ≠ channel.receiver)
    (headStep : Step event first nextFirst) (restSteps : StepAll event rest nextRest)
    (headEffect : Simulates event role first nextFirst) (restEffect : AllEffect event role rest nextRest) :
    Simulates event role (.branch (.ready channel) label sorts first rest)
      (.branch (.ready channel) label sorts nextFirst nextRest) := by
  intro _ project
  obtain ⟨_, exposed, head⟩ := project.exposes
  have effect : AllEffect event role (.cons label sorts first rest) (.cons label sorts nextFirst nextRest) :=
    .cons headEffect restEffect
  cases head with
  | absent invisible =>
    exact ⟨_, keep_absent (.underReady differentSender differentReceiver headStep restSteps) invisible exposed⟩
  | readySend sender distinct branches =>
    have idle : role ≠ event.subject := fun same => differentSender (same.symm.trans sender)
    have updated := effect.1 idle branches
    have sameLabels : (label :: nextRest.labels) = (label :: rest.labels) :=
      updated.labels.trans branches.labels.symm
    exact ⟨_, .idle idle, (HeadProjection.readySend sender (sameLabels.symm ▸ distinct) updated).projects exposed⟩
  | readyReceive receiver distinct branches =>
    have idle : role ≠ event.subject := fun same => differentReceiver (same.symm.trans receiver)
    have updated := effect.1 idle branches
    have sameLabels : (label :: nextRest.labels) = (label :: rest.labels) :=
      updated.labels.trans branches.labels.symm
    exact ⟨_, .idle idle, (HeadProjection.readyReceive receiver (sameLabels.symm ▸ distinct) updated).projects exposed⟩
  | readyHidden sender receiver all =>
    obtain ⟨localNext, update, nextProjection⟩ := headEffect ((all .here).projects exposed)
    obtain ⟨_, nextExposure, _⟩ := nextProjection.exposes
    refine ⟨localNext, update, HeadProjection.projects (.readyHidden sender receiver ?_) nextExposure⟩
    intro _ _ _ _ pos
    obtain ⟨_, beforePos, simulates⟩ := effect.2 pos
    obtain ⟨other, otherUpdate, otherProjection⟩ := simulates ((all beforePos).projects exposed)
    have same := update.unique project otherUpdate
    subst other
    obtain ⟨_, otherExposure, otherHead⟩ := otherProjection.exposes
    exact otherExposure.unique nextExposure ▸ otherHead

private theorem simulate_under_pending {event : E} {role : Fin n} {channel : Scoped.Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first nextFirst : G} {rest nextRest : GS} {index : Nat}
    (differentReceiver : event.subject ≠ channel.receiver)
    (step : Step event (.branch (.pending channel index) label sorts first rest)
      (.branch (.pending channel index) label sorts nextFirst nextRest))
    (effect : SelectedEffect event role index (.cons label sorts first rest) (.cons label sorts nextFirst nextRest)) :
    Simulates event role (.branch (.pending channel index) label sorts first rest)
      (.branch (.pending channel index) label sorts nextFirst nextRest) := by
  intro _ project
  obtain ⟨_, exposed, head⟩ := project.exposes
  cases head with
  | absent invisible => exact ⟨_, keep_absent step invisible exposed⟩
  | pendingReceive receiver distinct branches =>
    have idle : role ≠ event.subject := fun same => differentReceiver (same.symm.trans receiver)
    have updated := effect.1 idle branches
    have sameLabels : (label :: nextRest.labels) = (label :: rest.labels) :=
      updated.labels.trans branches.labels.symm
    exact ⟨_, .idle idle, (HeadProjection.pendingReceive receiver (sameLabels.symm ▸ distinct) updated).projects exposed⟩
  | pendingHidden receiver pos head =>
    obtain ⟨_, afterPos, simulates⟩ := effect.2 pos
    obtain ⟨_, update, afterProjection⟩ := simulates (head.projects exposed)
    obtain ⟨_, afterExposure, afterHead⟩ := afterProjection.exposes
    exact ⟨_, update, (HeadProjection.pendingHidden receiver afterPos afterHead).projects afterExposure⟩

private theorem simulate_endpoint {event : E} {before after : G} (step : Step event before after)
    (role : Fin n) : Simulates event role before after := by
  refine Step.rec
    (motive_1 := fun event before after _ => Simulates event role before after)
    (motive_2 := fun event before after _ => AllEffect event role before after)
    (motive_3 := fun event index before after _ => SelectedEffect event role index before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intros
    exact simulate_send .here .sendHead
  · intro _ _ _ _ _ _ _ selected
    exact simulate_send (.there selected) (.sendTail selected)
  · intros
    exact simulate_receive .here .receiveHead
  · intro _ _ _ _ _ _ _ selected
    exact simulate_receive (.there selected) (.receiveTail selected)
  · intro _ _ _ _ ih _ projected
    obtain ⟨_, exposed, head⟩ := projected.exposes
    cases head with
    | absent invisible => exact ih ((HeadProjection.absent (fun found => invisible (.unfold found))).projects exposed)
    | unfold afterUnfold => exact ih (afterUnfold.projects exposed)
  · intro _ _ _ _ _ _ _ _ sender receiver head rest headEffect restEffect
    exact simulate_under_ready sender receiver head rest headEffect restEffect
  · intro _ _ _ _ _ _ _ receiver step ih
    exact simulate_under_pending receiver (.underPendingHead receiver step) (.here ih)
  · intro _ _ _ _ _ _ _ _ receiver step ih
    exact simulate_under_pending receiver (.underPendingTail receiver step) (.there ih)
  · intro _
    refine ⟨fun _ projected => projected, ?_⟩
    intro _ _ _ _ impossible
    cases impossible
  · intro _ _ _ _ _ _ _ _ _ headEffect restEffect
    exact .cons headEffect restEffect
  · intro _ _ _ _ _ _ _ ih
    exact .here ih
  · intro _ _ _ _ _ _ _ _ ih
    exact .there ih

/-- Each asynchronous global step is matched by a step of the projected
endpoints and FIFO queues, preserving the projection of the residuals. -/
theorem global_step_to_local {event : E} {before after : G} {source : Configuration n Label SortName}
    (aligned : ProjectsConfiguration before source) (step : Step event before after) :
    ∃ next, Configuration.step event.toCfsm source next ∧ ProjectsConfiguration after next := by
  obtain ⟨nextQueue, queued, queueProjection⟩ := step_projects_queues step aligned.2
  obtain ⟨nextEndpoint, updates, proj⟩ :=
    simulate_endpoint step event.subject (aligned.1 event.subject)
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
      simpa [next, endpoints] using proj
    · have idle := Simulates.keeps (simulate_endpoint step role) active (aligned.1 role)
      simpa [next, endpoints, active] using idle

/-- The forward simulation preserves each finite execution prefix. -/
theorem global_run_to_local {trace : List E} {before after : G} {source : Configuration n Label SortName}
    (aligned : ProjectsConfiguration before source) (run : Run Step trace before after) :
    ∃ next, Run Configuration.step (trace.map Event.toCfsm) source next ∧ ProjectsConfiguration after next := by
  induction run generalizing source with
  | empty => exact ⟨source, .empty, aligned⟩
  | cons step _ ih =>
    obtain ⟨middle, moved, agrees⟩ := global_step_to_local aligned step
    obtain ⟨next, rest, residual⟩ := ih agrees
    exact ⟨next, .cons moved rest, residual⟩

end Mpst.Scoped.Async
