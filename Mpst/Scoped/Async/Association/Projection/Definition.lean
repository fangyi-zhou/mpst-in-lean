import Mpst.Scoped.Async.Association.Queues.Balanced
import Mpst.Scoped.Async.Association.Queues.Congruence
import Mpst.Scoped.Async.Projection.Half
import Mpst.Scoped.Merge.CoinductiveMerge
import Mpst.Scoped.Graph.ControlGraph

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative FullMerge Head Observe)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]

local notation "Runtime" => State (Fin n) Label SortName 0
local notation "Queue" => List (Fin n × (Label × List SortName))
local notation "LocalBranch" => Alternative Label SortName Endpoint

/-- The projection rules after exposing the global head. Queues are
represented by sender lists modulo permutation across different recipients. -/
inductive ProjectionHead (observe : Observe (Fin n) Label SortName Endpoint) (role : Fin n)
    (related : Runtime → Queue → Endpoint → Prop) : Runtime → Queue → Endpoint → Prop where
  | end : observe localType .end → ProjectionHead observe role related .end [] localType
  | readyActive {channel : Channel (Fin n)} {peer : Fin n} {menu : List LocalBranch} :
      VisibleTo role (.ready channel) direction peer →
      observe localType (.choice direction peer localFirst localRest) →
      (localFirst :: localRest).Perm menu →
      MenuMatches (fun next endpoint => related next queue endpoint) menu (.cons label sorts first rest) →
      ProjectionHead observe role related (.branch (.ready channel) label sorts first rest) queue localType
  | readyHidden {channel : Channel (Fin n)} {menu : List LocalBranch} :
      role ≠ channel.sender → role ≠ channel.receiver →
      MenuMatches (fun next endpoint => related next queue endpoint) menu (.cons label sorts first rest) →
      FullMerge observe (menu.map Alternative.next) localType →
      ProjectionHead observe role related (.branch (.ready channel) label sorts first rest) queue localType
  | pendingSender {channel : Channel (Fin n)} :
      role = channel.sender →
      QueueCongruent queue ((channel.receiver, (label, sorts)) :: tail) →
      related next tail localType →
      ProjectionHead observe role related (.branch (.pending channel 0) label sorts next .nil) queue localType
  | pendingReceiver {channel : Channel (Fin n)} :
      role = channel.receiver →
      observe localType (.choice .receive channel.sender ⟨label, sorts, continuation⟩ []) →
      related next queue continuation →
      ProjectionHead observe role related (.branch (.pending channel 0) label sorts next .nil) queue localType
  | pendingHidden {channel : Channel (Fin n)} :
      role ≠ channel.sender → role ≠ channel.receiver →
      related next queue localType →
      ProjectionHead observe role related (.branch (.pending channel 0) label sorts next .nil) queue localType

omit [DecidableEq Label] in
private theorem menu_mono {left right : Runtime → Queue → Endpoint → Prop} {queue target : Queue}
    {menu : List LocalBranch} {branches : Alternatives (Fin n) Label SortName 0}
    (matched : MenuMatches (fun next endpoint => left next queue endpoint) menu branches)
    (lift : ∀ {global endpoint}, left global queue endpoint → right global target endpoint) :
    MenuMatches (fun next endpoint => right next target endpoint) menu branches := by
  induction matched with
  | nil => exact .nil
  | cons head _ ih => exact .cons (lift head) ih

theorem ProjectionHead.mono {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {left right : Runtime → Queue → Endpoint → Prop} {global : Runtime} {queue : Queue} {localType : Endpoint}
    (projected : ProjectionHead observe role left global queue localType)
    (lift : ∀ {global queue endpoint}, left global queue endpoint → right global queue endpoint) :
    ProjectionHead observe role right global queue localType := by
  cases projected with
  | «end» visible => exact .end visible
  | readyActive participant visible order branches => exact .readyActive participant visible order (menu_mono branches lift)
  | readyHidden sender receiver branches merged => exact .readyHidden sender receiver (menu_mono branches lift) merged
  | pendingSender sender queued next => exact .pendingSender sender queued (lift next)
  | pendingReceiver receiver visible next => exact .pendingReceiver receiver visible (lift next)
  | pendingHidden sender receiver next => exact .pendingHidden sender receiver (lift next)

/-- Definition 4 as a greatest fixed point. The local observer supports
scoped syntax, regular graphs, and session trees with nonregular behavior. -/
def Projects (observe : Observe (Fin n) Label SortName Endpoint) (role : Fin n)
    (global : Runtime) (queue : Queue) (localType : Endpoint) : Prop :=
  (hasActingParticipant role global = false → observe localType .end) ∧
  (hasQueuedSender role global = false → queue = []) ∧
  ∃ head, Term.Exposes global head ∧ ProjectionHead observe role (Projects observe role) head queue localType
coinductive_fixpoint monotonicity by
  intro left right included _ _ _
  rintro ⟨inactive, empty, head, exposed, projected⟩
  exact ⟨inactive, empty, head, exposed, projected.mono (fun proof => included _ _ _ proof)⟩

theorem Projects.heads {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {global : Runtime} {queue : Queue} {localType : Endpoint}
    (projected : Projects observe role global queue localType) :
    (hasActingParticipant role global = false → observe localType .end) ∧
    (hasQueuedSender role global = false → queue = []) ∧
    ∃ head, Term.Exposes global head ∧ ProjectionHead observe role (Projects observe role) head queue localType :=
  Projects.eq_1 observe role global queue localType ▸ projected

theorem Projects.of_head {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {global head : Runtime} {queue : Queue} {localType : Endpoint}
    (inactive : hasActingParticipant role global = false → observe localType .end)
    (empty : hasQueuedSender role global = false → queue = [])
    (exposed : Term.Exposes global head)
    (projected : ProjectionHead observe role (Projects observe role) head queue localType) :
    Projects observe role global queue localType :=
  (Projects.eq_1 observe role global queue localType).symm ▸ ⟨inactive, empty, head, exposed, projected⟩

theorem Projects.terminated {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n} {localType : Endpoint}
    (visible : observe localType .end) : Projects observe role .end [] localType :=
  .of_head (fun _ => visible) (fun _ => rfl) .end (.end visible)

/-- A projected sender queue can be replaced by any queue with the same
per-recipient FIFO contents. -/
theorem Projects.queue_congr {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {global : Runtime} {before after : Queue} {localType : Endpoint}
    (projected : Projects observe role global before localType) (same : QueueCongruent after before) :
    Projects observe role global after localType := by
  let related (global : Runtime) (queue : Queue) (type : Endpoint) :=
    ∃ original, Projects observe role global original type ∧ QueueCongruent queue original
  apply Projects.coinduct observe role related ?_ global after localType ⟨before, projected, same⟩
  rintro global queue type ⟨original, projection, equivalent⟩
  obtain ⟨inactive, empty, head, exposed, originalHead⟩ := projection.heads
  refine ⟨inactive, fun off => equivalent.eq_nil (empty off), head, exposed, ?_⟩
  cases originalHead with
  | «end» seen =>
    obtain rfl := equivalent.eq_nil rfl
    exact .end seen
  | readyActive participant seen order branches =>
    exact .readyActive participant seen order (menu_mono branches (fun child => ⟨_, child, equivalent⟩))
  | readyHidden sender receiver branches merged =>
    exact .readyHidden sender receiver (menu_mono branches (fun child => ⟨_, child, equivalent⟩)) merged
  | pendingSender sender queued next =>
    exact .pendingSender sender (equivalent.trans queued) ⟨_, next, .refl⟩
  | pendingReceiver receiver seen next =>
    exact .pendingReceiver receiver seen ⟨_, next, equivalent⟩
  | pendingHidden sender receiver next =>
    exact .pendingHidden sender receiver ⟨_, next, equivalent⟩

theorem Projects.unfold {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {body : State (Fin n) Label SortName 1} {queue : Queue} {localType : Endpoint}
    (projected : Projects observe role (.mu body) queue localType) :
    Projects observe role body.unfold queue localType := by
  obtain ⟨inactive, empty, head, visible, next⟩ := projected.heads
  cases visible with
  | unfold visible =>
    exact .of_head (fun off => inactive (hasActingParticipant_unfold role body ▸ off))
      (fun off => empty (hasQueuedSender_unfold role body ▸ off)) visible next

omit [DecidableEq Label] in
private theorem eq_channel_iff_receiver {tracked : Cfsm.Channel n} {channel : Channel (Fin n)}
    (sameSender : tracked.sender = channel.sender) : tracked = fifoChannel channel ↔ tracked.receiver = channel.receiver := by
  cases tracked
  cases channel
  simp_all [fifoChannel, Cfsm.Channel.mk.injEq]

/-- The journal projection's sender queue agrees with the existing
per-channel projection on every channel for which both are defined. -/
theorem Projects.agrees_on_channel {observe : Observe (Fin n) Label SortName Endpoint}
    {tracked : Cfsm.Channel n} {global : Runtime} {queue : Queue} {localType : Endpoint}
    {messages : List (Label × List SortName)} (projected : Projects observe tracked.sender global queue localType)
    (channelProjection : ChannelProjection tracked global messages) :
    messagesFor tracked.receiver queue = messages := by
  revert queue localType
  refine ChannelProjection.rec
    (motive_1 := fun term messages _ => ∀ {queue localType},
      Projects observe tracked.sender term queue localType → messagesFor tracked.receiver queue = messages)
    (motive_2 := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ channelProjection
  · intro _ _ projected
    have empty := projected.heads.2.1 rfl
    simp [empty, messagesFor]
  · intro index
    exact index.elim0
  · intro body _ _ projected
    have empty := projected.heads.2.1 (hasQueuedSender_initial _ (.mu body))
    simp [empty, messagesFor]
  · intro _ _ _ _ _ _ _ _ _ ih _ _ _ projected
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    have shown := exposed.unique Term.Exposes.branch
    subst shown
    cases atHead with
    | readyActive _ _ _ branches | readyHidden _ _ branches _ =>
      cases branches with
      | cons first _ => exact ih first
  · intro _ _ _ _ _ _ _ _ _ channel chosen _ ih _ _ projected
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    have shown := exposed.unique Term.Exposes.branch
    subst shown
    cases atHead with
    | pendingSender sender queued next =>
      cases chosen
      rw [queued.messagesFor_eq tracked.receiver]
      have tail := ih next
      unfold messagesFor at tail
      simp only [messagesFor, List.filterMap_cons, tail, prependMessage, eq_channel_iff_receiver sender]
      by_cases same : tracked.receiver = channel.receiver <;> simp [same, eq_comm]
    | pendingReceiver receiver _ next =>
      cases chosen
      have different : tracked ≠ fifoChannel channel := fun same =>
        channel.distinct ((congrArg Cfsm.Channel.sender same).symm.trans receiver)
      simpa [prependMessage, different] using ih next
    | pendingHidden sender _ next =>
      cases chosen
      have different : tracked ≠ fifoChannel channel := fun same =>
        sender (congrArg Cfsm.Channel.sender same)
      simpa [prependMessage, different] using ih next
  · intros
    trivial
  · intros
    trivial

/-- A projected sender queue has no messages addressed to the sender itself. -/
theorem Projects.no_self_messages {observe : Observe (Fin n) Label SortName Endpoint}
    {role : Fin n} {tracked : Cfsm.Channel n} {global : Runtime} {queue : Queue}
    {localType : Endpoint} {messages : List (Label × List SortName)}
    (projected : Projects observe role global queue localType)
    (fifo : ChannelProjection tracked global messages) : messagesFor role queue = [] := by
  revert queue localType
  refine ChannelProjection.rec
    (motive_1 := fun term _ _ => ∀ {queue localType},
      Projects observe role term queue localType → messagesFor role queue = [])
    (motive_2 := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ fifo
  · intro _ _ projected
    simp [projected.heads.2.1 rfl, messagesFor]
  · intro index
    exact index.elim0
  · intro body _ _ projected
    simp [projected.heads.2.1 (hasQueuedSender_initial _ (.mu body)), messagesFor]
  · intro _ _ _ _ _ _ _ _ _ ih _ _ _ projected
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases atHead with
    | readyActive _ _ _ branches | readyHidden _ _ branches _ =>
      cases branches with
      | cons first _ => exact ih first
  · intro _ _ _ _ _ _ _ _ _ channel chosen _ ih _ _ projected
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases atHead with
    | pendingSender sender queued next =>
      cases chosen
      have different : channel.receiver ≠ role := fun same => channel.distinct (sender.symm.trans same.symm)
      rw [queued.messagesFor_eq role]
      simpa [messagesFor, different] using ih next
    | pendingReceiver _ _ next | pendingHidden _ _ next =>
      cases chosen
      exact ih next
  · intros
    trivial
  · intros
    trivial

/-- In every sender projection, a matched global send appends its actual
message to the recipient FIFO and leaves the other recipient FIFOs intact. -/
theorem Projects.send_queue {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {global residual : Runtime}
    {before after : Queue} {source target : Endpoint}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : Projects observe message.sender global before source)
    (projectedAfter : Projects observe message.sender residual after target)
    (fifo : QueueProjection global queues)
    (moved : StepWith accepts ⟨.send, message⟩ global residual) :
    QueueCongruent after (before ++ [(message.receiver, (message.label, message.payloads))]) := by
  let event := (Event.mk .send message).toCfsm
  obtain ⟨next, step, residualFifo⟩ := step_projects_queues moved fifo
  apply (queueCongruent_iff_messagesFor_eq _ _).mpr
  intro recipient
  by_cases self : recipient = message.sender
  · subst recipient
    rw [projectedAfter.no_self_messages (residualFifo event.channel)]
    have empty := projected.no_self_messages (fifo event.channel)
    unfold messagesFor at empty
    simp [messagesFor, List.filterMap_append, empty, message.distinct.symm]
  · let tracked : Cfsm.Channel n := ⟨message.sender, recipient, Ne.symm self⟩
    have sourceFifo : messagesFor recipient before = queues tracked :=
      projected.agrees_on_channel (fifo tracked)
    have targetFifo : messagesFor recipient after = next tracked :=
      projectedAfter.agrees_on_channel (residualFifo tracked)
    rw [targetFifo]
    unfold messagesFor at sourceFifo
    by_cases selected : recipient = message.receiver
    · subst recipient
      change next event.channel = _
      rw [show next event.channel = queues event.channel ++ [event.message] from step.1]
      simp [messagesFor, List.filterMap_append, sourceFifo, event, Event.toCfsm, tracked]
    · have other : tracked ≠ event.channel := fun equal => selected (congrArg Cfsm.Channel.receiver equal)
      rw [step.2 tracked other]
      simp [messagesFor, List.filterMap_append, sourceFifo, Ne.symm selected]

theorem Projects.fifos_eq {observe : Observe (Fin n) Label SortName Endpoint}
    {global : Runtime} {endpoints : Fin n → Endpoint} {queues : SenderQueues n (Label × List SortName)}
    {fifos : Cfsm.Queues n (Label × List SortName)}
    (projected : ∀ role, Projects observe role global (queues role) (endpoints role))
    (fifoProjection : QueueProjection global fifos) : queues.fifos = fifos := by
  funext channel
  exact (projected channel.sender).agrees_on_channel (fifoProjection channel)

/-- A projected context at the end of a source run has the FIFO contents
obtained by executing that run from the empty queues. -/
theorem Projects.fifos_after_run {observe : Observe (Fin n) Label SortName Endpoint}
    {global : Scoped.Global (Fin n) Label SortName 0} {after : Runtime} {trace : List (Event (Fin n) Label SortName)}
    {endpoints : Fin n → Endpoint} {queues : SenderQueues n (Label × List SortName)}
    (run : Run (StepWith accepts) trace (initial global) after)
    (projected : ∀ role, Projects observe role after (queues role) (endpoints role)) :
    Run Cfsm.QueueStep (trace.map Event.toCfsm) Cfsm.emptyQueues queues.fifos := by
  obtain ⟨_, walked, fifoProjection⟩ := initial_run_projects_queues run
  rwa [Projects.fifos_eq projected fifoProjection]

end Mpst.Scoped.Async.Association
