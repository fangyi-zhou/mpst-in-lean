import Mpst.Scoped.Async.Association.Projection.Definition
import Mpst.Scoped.Async.Association.Inversion


namespace Mpst.Scoped.Async.Association

open Local (Alternative Head Observe)

variable {n : Nat} {Label SortName Endpoint : Type}

local notation "R" => State (Fin n) Label SortName 0
local notation "Msg" => Label × List SortName
local notation "Communication" => Mpst.Communication (Fin n) Label SortName
local notation "Queue" => List (Fin n × Msg)

/-- Follow the leading, already selected pending messages to the first
ready interaction or termination, exposing leading recursion at the tip. -/
inductive PendingFrontier : R → List Communication → R → Prop where
  | end : Term.Exposes before .end → PendingFrontier before [] .end
  | ready : Term.Exposes before (.branch (.ready channel) label sorts first rest) →
      PendingFrontier before [] (.branch (.ready channel) label sorts first rest)
  | pending {message : Communication} :
      PendingFrontier next entries tip →
      PendingFrontier (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
        (message :: entries) tip

private theorem exposes_preserves_queued_senders {before head : R} (exposes : Term.Exposes before head)
    (role : Fin n) : hasQueuedSender role head = hasQueuedSender role before := by
  induction exposes with
  | «end» | branch => rfl
  | unfold _ ih => exact ih.trans (hasQueuedSender_unfold role _)

private theorem at_initial_frontier [DecidableEq Label] {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {source : Global (Fin n) Label SortName 0} {head : R} {queue : Queue} {endpoint : Endpoint}
    (exposed : Term.Exposes (initial source) head)
    (projected : ProjectionHead observe role (Projects observe role) head queue endpoint) :
    ∃ tip, PendingFrontier (initial source) [] tip := by
  have empty (owner : Fin n) : hasQueuedSender owner head = false :=
    (exposes_preserves_queued_senders exposed owner).trans (hasQueuedSender_initial owner source)
  cases projected with
  | «end» _ => exact ⟨_, .end exposed⟩
  | readyActive _ _ _ _ | readyHidden _ _ _ _ => exact ⟨_, .ready exposed⟩
  | pendingSender _ _ _ | pendingReceiver _ _ _ | pendingHidden _ _ _ =>
    rename_i channel _ _ _
    have impossible := empty channel.sender
    simp [hasQueuedSender_pending] at impossible

/-- A projected state with a projected FIFO has a finite leading
pending prefix. The FIFO projection supplies the induction and ensures
that recursion binders contain source syntax. -/
theorem PendingFrontier.exists_of_projection [DecidableEq Label]
    {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {global : R} {queue : Queue} {endpoint : Endpoint}
    {tracked : Cfsm.Channel n} {messages : List Msg}
    (fifo : ChannelProjection tracked global messages)
    (projected : Projects observe role global queue endpoint) :
    ∃ entries tip, PendingFrontier global entries tip := by
  revert queue endpoint
  refine ChannelProjection.rec
    (motive_1 := fun global _ _ => ∀ {queue endpoint},
      Projects observe role global queue endpoint → ∃ entries tip, PendingFrontier global entries tip)
    (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ fifo
  · intro _ _ _
    exact ⟨[], _, .end .end⟩
  · intro index
    exact index.elim0
  · intro body queue endpoint projected
    obtain ⟨_, _, head, exposed, atHead⟩ := projected.heads
    obtain ⟨tip, leading⟩ := at_initial_frontier (source := .mu body) exposed atHead
    exact ⟨[], tip, leading⟩
  · intros
    exact ⟨[], _, .ready .branch⟩
  · intro firstLabel firstSorts first rest picked payload next selected _ channel offered fifoNext ih queue endpoint projected
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases atHead with
    | pendingSender _ _ child | pendingReceiver _ _ child | pendingHidden _ _ child =>
      cases offered with
      | here =>
        obtain ⟨entries, tip, lead⟩ := ih child
        let sent : Communication := ⟨channel.sender, channel.receiver, channel.distinct, firstLabel, firstSorts⟩
        exact ⟨sent :: entries, tip, .pending (message := sent) lead⟩
  · intros
    trivial
  · intros
    trivial

/-- Read the messages on one channel from a leading pending prefix. -/
def pendingMessages (tracked : Cfsm.Channel n) (entries : List Communication) : List Msg :=
  entries.filterMap fun sent =>
    if tracked = (Event.mk .send sent).toCfsm.channel then some (sent.label, sent.payloads) else none

/-- A leading pending prefix gives a FIFO prefix on every channel, in
the order of its pending messages. -/
theorem PendingFrontier.fifo_prefix {global tip : R} {entries : List Communication}
    (leading : PendingFrontier global entries tip)
    {tracked : Cfsm.Channel n} {messages : List Msg} (fifo : ChannelProjection tracked global messages) :
    pendingMessages tracked entries <+: messages := by
  induction leading generalizing messages with
  | «end» _ | ready _ => exact ⟨messages, rfl⟩
  | @pending next entries tip message _ ih =>
    cases fifo with
    | pending offered child =>
      cases offered
      obtain ⟨rest, rfl⟩ := ih child
      refine ⟨rest, ?_⟩
      change _ = prependMessage tracked (Event.mk .send message).toCfsm.channel (message.label, message.payloads)
          (pendingMessages tracked entries ++ rest)
      by_cases active : tracked = (Event.mk .send message).toCfsm.channel <;>
        simp [pendingMessages, prependMessage, active]

/-- Every sender of an en-route message counted in the prefix is a role
of the original state. -/
theorem PendingFrontier.sender_participates {global tip : R} {entries : List Communication}
    (leading : PendingFrontier global entries tip) {message : Communication} (member : message ∈ entries) :
    hasParticipant message.sender global = true := by
  rw [hasParticipant_split]
  apply Bool.or_eq_true_iff.mpr
  right
  induction leading with
  | «end» _ | ready _ => cases member
  | @pending next entries tip sent _ ih =>
    rw [hasQueuedSender_pending]
    rcases List.mem_cons.mp member with rfl | later
    · simp [Global.channel]
    · exact Bool.or_eq_true_iff.mpr (.inr (ih later))

theorem Participates.of_exposes {role : Fin n} {before head : R}
    (exposed : Term.Exposes before head) (present : Participates role head) : Participates role before := by
  induction exposed with
  | «end» | branch => exact present
  | unfold _ ih => exact .unfold (ih present)

theorem PendingFrontier.lift_tip_participant {global tip : R} {entries : List Communication} {role : Fin n}
    (leading : PendingFrontier global entries tip) (present : Participates role tip) : Participates role global := by
  induction leading with
  | «end» exposed | ready exposed => exact Participates.of_exposes exposed present
  | pending _ ih => exact .underPending .here (ih present)

theorem PendingFrontier.receiver_participates {global tip : R} {entries : List Communication}
    (leading : PendingFrontier global entries tip) {message : Communication} (member : message ∈ entries) :
    Participates message.receiver global := by
  induction leading with
  | «end» _ | ready _ => cases member
  | @pending next entries tip sent _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact .pending rfl
    · exact .underPending .here (ih later)

/-- Every global step starts from an exposed interaction. -/
theorem StepWith.exposes_branch {accepts : List SortName → List SortName → Prop}
    {event : Event (Fin n) Label SortName} {before after : R} (moved : StepWith accepts event before after) :
    ∃ phase label sorts first rest, Term.Exposes before (.branch phase label sorts first rest) := by
  refine StepWith.rec
    (motive_1 := fun _ before _ _ =>
      ∃ phase label sorts first rest, Term.Exposes before (.branch phase label sorts first rest))
    (motive_2 := fun _ _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intros
    exact ⟨_, _, _, _, _, .branch⟩
  · intros
    exact ⟨_, _, _, _, _, .branch⟩
  · intro _ _ _ _ ih
    obtain ⟨phase, label, sorts, first, rest, exposed⟩ := ih
    exact ⟨phase, label, sorts, first, rest, .unfold exposed⟩
  · intros
    exact ⟨_, _, _, _, _, .branch⟩
  · intros
    exact ⟨_, _, _, _, _, .branch⟩
  · intros
    exact ⟨_, _, _, _, _, .branch⟩
  · intros
    trivial
  · intros
    trivial
  · intros
    trivial

/-- An enabled global state has a leading pending prefix and a role
with an action at its head or its first ready interaction. -/
theorem PendingFrontier.exists_of_step [DecidableEq Label]
    {accepts : List SortName → List SortName → Prop}
    {observe : Observe (Fin n) Label SortName Endpoint}
    {event : Event (Fin n) Label SortName} {global residual : R} {queues : Cfsm.Queues n Msg}
    (moved : StepWith accepts event global residual)
    (fifo : QueueProjection global queues)
    (projects : ∀ role, hasParticipant role global = true → ∃ queue type, Projects observe role global queue type) :
    ∃ entries tip, PendingFrontier global entries tip ∧ (tip = .end → entries ≠ []) := by
  obtain ⟨phase, _, _, _, _, exposed⟩ := moved.exposes_branch
  have someRole : ∃ role, Participates role global := by
    cases phase with
    | ready channel => exact ⟨channel.receiver, Participates.of_exposes exposed (.ready (.inr rfl))⟩
    | pending channel _ => exact ⟨channel.receiver, Participates.of_exposes exposed (.pending rfl)⟩
  obtain ⟨role, acts⟩ := someRole
  have present : hasParticipant role global = true := by
    rw [hasParticipant_split, hasActingParticipant_of_participates acts]
    rfl
  obtain ⟨_, _, projected⟩ := projects role present
  obtain ⟨entries, tip, leading⟩ := PendingFrontier.exists_of_projection (fifo event.toCfsm.channel) projected
  refine ⟨entries, tip, leading, ?_⟩
  rintro rfl rfl
  cases leading with
  | «end» ended => cases ended.unique exposed

private theorem Projects.expose [DecidableEq Label] {observe : Observe (Fin n) Label SortName Endpoint}
    {role : Fin n} {source head : R} {queue : Queue} {endpoint : Endpoint}
    (exposed : Term.Exposes source head) (projected : Projects observe role source queue endpoint) :
    Projects observe role head queue endpoint := by
  induction exposed with
  | «end» | branch => exact projected
  | unfold _ ih => exact ih projected.unfold

local notation "Act" => Local.Async.Action (Fin n) Label SortName

/-- The selected role observes these leading pending messages as inputs. -/
def pendingInputs (role : Fin n) (entries : List Communication) : List Act :=
  entries.filterMap fun sent =>
    if role = sent.receiver then some ⟨.receive, sent.sender, sent.label, sent.payloads⟩ else none

/-- A prefix whose heads each offer exactly the indicated input. -/
inductive SingletonInputPrefix (observe : Observe (Fin n) Label SortName Endpoint) :
    List Act → Endpoint → Endpoint → Prop where
  | empty : SingletonInputPrefix observe [] endpoint endpoint
  | input {peer : Fin n} : observe endpoint (.choice .receive peer ⟨label, sorts, next⟩ []) →
      SingletonInputPrefix observe rest next tip →
      SingletonInputPrefix observe (⟨.receive, peer, label, sorts⟩ :: rest) endpoint tip

/-- The endpoint of any role sees its pending inputs in order, then
continues with a projection of the frontier tip. -/
theorem PendingFrontier.projects_inputs [DecidableEq Label]
    {observe : Observe (Fin n) Label SortName Endpoint} {role : Fin n}
    {global tip : R} {entries : List Communication} {queue : Queue} {endpoint : Endpoint}
    (leading : PendingFrontier global entries tip) (projected : Projects observe role global queue endpoint) :
    ∃ remaining continuation, SingletonInputPrefix observe (pendingInputs role entries) endpoint continuation ∧
      Projects observe role tip remaining continuation := by
  induction leading generalizing queue endpoint with
  | «end» exposed | ready exposed => exact ⟨queue, endpoint, .empty, projected.expose exposed⟩
  | @pending next entries tip message _ ih =>
    obtain ⟨_, _, _, exposed, atHead⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases atHead with
    | pendingSender sender _ child =>
      have away : role ≠ message.receiver := fun same => message.distinct (sender.symm.trans same)
      obtain ⟨remaining, continuation, inputs, final⟩ := ih child
      exact ⟨remaining, continuation, by simpa [pendingInputs, away] using inputs, final⟩
    | pendingReceiver receiver see child =>
      obtain ⟨remaining, continuation, inputs, final⟩ := ih child
      have here : role = message.receiver := receiver
      exact ⟨remaining, continuation, by simpa [pendingInputs, here, Global.channel] using SingletonInputPrefix.input see inputs, final⟩
    | pendingHidden _ away child =>
      have away : role ≠ message.receiver := away
      obtain ⟨remaining, continuation, inputs, final⟩ := ih child
      exact ⟨remaining, continuation, by simpa [pendingInputs, away] using inputs, final⟩

private theorem pendingMessages_eq_inputs (tracked : Cfsm.Channel n) (entries : List Communication) :
    pendingMessages tracked entries = (pendingInputs tracked.receiver entries).filterMap (fun act =>
      if act.peer = tracked.sender then some (act.label, act.sorts) else none) := by
  induction entries with
  | nil => rfl
  | cons sent rest ih =>
    have channelEq : tracked = (Event.mk .send sent).toCfsm.channel ↔
        sent.sender = tracked.sender ∧ tracked.receiver = sent.receiver := by
      cases tracked
      simp only [Event.toCfsm, Cfsm.Channel.mk.injEq]
      exact ⟨fun pair => ⟨pair.1.symm, pair.2⟩, fun pair => ⟨pair.1.symm, pair.2⟩⟩
    unfold pendingMessages pendingInputs at ih ⊢
    by_cases receiver : tracked.receiver = sent.receiver
    · by_cases sender : sent.sender = tracked.sender <;>
        simp [channelEq, receiver, sender, ih]
    · simp [channelEq, receiver, ih]

/-- The first input for a channel in the leading prefix is supplied by
the projected FIFO head of that channel. -/
theorem PendingFrontier.receive_fifo_head {role : Fin n} {peer : Fin n} {label : Label}
    {sorts : List SortName} {global tip : R} {entries : List Communication} {queues : Cfsm.Queues n Msg}
    (leading : PendingFrontier global entries tip) (fifo : QueueProjection global queues)
    {skipped tail : List Act}
    (selected : pendingInputs role entries = skipped ++ (⟨.receive, peer, label, sorts⟩ : Act) :: tail)
    (earliest : ∀ act ∈ skipped, act.peer ≠ peer) :
    ∃ (different : peer ≠ role) (rest : List Msg), hasParticipant peer global = true ∧
      queues (⟨peer, role, different⟩ : Cfsm.Channel n) = (label, sorts) :: rest := by
  have on : (⟨.receive, peer, label, sorts⟩ : Act) ∈ pendingInputs role entries := by
    rw [selected]
    exact List.mem_append_right _ List.mem_cons_self
  unfold pendingInputs at on
  obtain ⟨sent, member, fromInputs⟩ := List.mem_filterMap.mp on
  by_cases receives : role = sent.receiver
  · have fromPeer : sent.sender = peer := by simpa [receives] using congrArg (Option.map Local.Async.Action.peer) fromInputs
    have different : peer ≠ role := by simpa only [← fromPeer, receives] using sent.distinct
    let tracked : Cfsm.Channel n := ⟨peer, role, different⟩
    let pick (act : Act) : Option Msg := if act.peer = peer then some (act.label, act.sorts) else none
    have notYet : skipped.filterMap pick = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro entry present
      obtain ⟨act, found, visible⟩ := List.mem_filterMap.mp present
      simp [pick, earliest act found] at visible
    obtain ⟨left, filled⟩ := leading.fifo_prefix (fifo tracked)
    rw [pendingMessages_eq_inputs, show tracked.receiver = role from rfl, selected, List.filterMap_append] at filled
    change (skipped.filterMap pick ++ (_ :: tail).filterMap pick) ++ left = queues tracked at filled
    rw [notYet] at filled
    simp [pick] at filled
    exact ⟨different, tail.filterMap pick ++ left, fromPeer ▸ leading.sender_participates member, filled.symm⟩
  · simp [receives] at fromInputs

end Mpst.Scoped.Async.Association
