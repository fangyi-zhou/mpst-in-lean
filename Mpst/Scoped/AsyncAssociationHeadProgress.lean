import Mpst.Scoped.AsyncAssociationQueueProgress
import Mpst.Scoped.AsyncAssociationSubtypingTransport

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (SyncSubSubsort Tree)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifo" => FifoEvent n Label SortName
local notation "Msg" => Label × List SortName
local notation "Fifos" => Cfsm.Queues n Msg

private theorem ready_head_step {event : Fifo} {before after : R} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    (exposed : Term.Exposes before (.branch (.ready channel) label sorts first rest))
    (moved : GlobalFifoStep subsort event before after) :
    if event.direction = .send ∧ event.channel = fifoChannel channel then
      ∃ next, after = .branch (.pending channel 0) event.message.1 event.message.2 next .nil
    else
      ∃ label' sorts' first' rest', Term.Exposes after (.branch (.ready channel) label' sorts' first' rest') := by
  change SubsortedStep subsort (Event.ofCfsm event) before after at moved
  rw [← Event.toCfsm_ofCfsm event]
  have atHead := moved.at_exposed exposed
  generalize Event.ofCfsm event = action at atHead ⊢
  cases atHead with
  | send _ _ =>
    simp [Event.toCfsm, fifoChannel, Global.channel]
  | underReady away _ =>
    have other : ¬ (action.toCfsm.direction = .send ∧ action.toCfsm.channel = fifoChannel channel) := by
      rintro ⟨dir, onChannel⟩
      apply away
      have sender := congrArg Cfsm.Channel.sender onChannel
      cases action with
      | mk direction message =>
        cases direction with
        | send => exact sender
        | receive => cases dir
    simp only [other, ite_false]
    exact ⟨_, _, _, _, .branch⟩
  | anticipateSend _ different _ =>
    simp only [Event.toCfsm, fifoChannel, true_and]
    split
    · rename_i same
      exact (different (congrArg Cfsm.Channel.receiver same)).elim
    · exact ⟨_, _, _, _, .branch⟩

private theorem pending_head_step {event : Fifo} {before after : R} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {next : R}
    (exposed : Term.Exposes before (.branch (.pending channel 0) label sorts next .nil))
    (moved : GlobalFifoStep subsort event before after) :
    if event.direction = .receive ∧ event.channel = fifoChannel channel then
      event.message = (label, sorts) ∧ after = next
    else
      ∃ tail, Term.Exposes after (.branch (.pending channel 0) label sorts tail .nil) := by
  change SubsortedStep subsort (Event.ofCfsm event) before after at moved
  rw [← Event.toCfsm_ofCfsm event]
  have atHead := moved.at_exposed exposed
  generalize Event.ofCfsm event = action at atHead ⊢
  cases atHead with
  | receive =>
    simp [Event.toCfsm, fifoChannel, Global.channel]
  | underPending permits _ =>
    have other : ¬ (action.toCfsm.direction = .receive ∧ action.toCfsm.channel = fifoChannel channel) := by
      rintro ⟨dir, same⟩
      rcases permits with sending | away
      · change action.direction = .receive at dir
        cases sending.symm.trans dir
      · exact away (fifoChannel_eq_iff.mp same)
    simp only [other, ite_false]
    exact ⟨_, .branch⟩

variable [DecidableEq Label]

/-- The current endpoint is a structural subtype of its projection. -/
def RoleStructurallyAssociated (global : R) (context : Context) (role : Fin n) : Prop :=
  ∃ endpoint queue projected,
    context.endpoint role = some endpoint ∧
    Projects Tree.observes role global queue projected ∧
    SyncSubSubsort subsort observe Tree.observes endpoint projected

/-- All participating endpoints are structurally below their projections.
Asynchronous association supplies the queue comparison separately. -/
def StructurallyAssociated (global : R) (context : Context) : Prop :=
  ∀ role, hasParticipant role global = true →
    RoleStructurallyAssociated (subsort := subsort) (observe := observe) global context role

omit [DecidableEq Label] in
private theorem present_of_exposes {before head : R} {role : Fin n}
    (exposed : Term.Exposes before head) (acts : Participates role head) :
    hasParticipant role before = true := by
  rw [hasParticipant_split, hasActingParticipant_of_participates (Participates.of_exposes exposed acts)]
  rfl

/-- A ready global head enables a local send on the same channel under
structural subtyping. The sender chooses the label. -/
theorem StructurallyAssociated.head_send {before : R} {context : Context} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (exposed : Term.Exposes before (.branch (.ready channel) label sorts first rest)) :
    ∃ label' sorts' after,
      ContextStep subsort observe ⟨.send, fifoChannel channel, label', sorts'⟩ context after := by
  obtain ⟨_, _, _, endpoint, projected, typed⟩ :=
    structural channel.sender (present_of_exposes exposed (.ready (.inl rfl)))
  obtain ⟨_, _, _, visible, head⟩ := projected.heads
  obtain rfl := visible.unique exposed
  cases head with
  | readyActive participant seen _ _ =>
    cases participant with
    | readySend _ =>
      obtain ⟨_, _, observed, observeProjected, comparison⟩ := typed.heads
      rw [Tree.observes_functional observeProjected seen] at comparison
      cases comparison with
      | @send selected remaining _ _ _ =>
        obtain ⟨after, moved⟩ := ContextStep.send_of_endpoint (channel := fifoChannel channel)
          (subsort := subsort) endpoint ⟨_, observed, .choose (List.mem_cons_self (a := selected))⟩
        exact ⟨_, _, after, moved⟩
    | readyReceive same => exact (channel.distinct same).elim
  | readyHidden notSender _ _ _ => exact (notSender rfl).elim

omit [DecidableEq Label] in
private theorem head_receive_fifo {before : R} {channel : Channel (Fin n)} {queues : Fifos}
    {label : Label} {sorts : List SortName} {next : R}
    (exposed : Term.Exposes before (.branch (.pending channel 0) label sorts next .nil))
    (fifo : QueueProjection before queues) :
    ∃ rest, queues (fifoChannel channel) = (label, sorts) :: rest := by
  have onChannel := (fifo (fifoChannel channel)).expose exposed
  generalize contents : queues (fifoChannel channel) = messages at onChannel
  cases onChannel with
  | pending selected _ =>
    cases selected
    rename_i tail projection
    exact ⟨tail, by rw [prependMessage, ite_eq_left rfl]⟩

/-- A pending global head enables a local receive of the same label
under structural subtyping and the projected FIFO comparison. -/
theorem StructurallyAssociated.head_receive
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {before : R} {context : Context} {queues : Fifos} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {next : R}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (associated : AssociatedContext subsort observe Tree.observes before context)
    (exposed : Term.Exposes before (.branch (.pending channel 0) label sorts next .nil))
    (fifo : QueueProjection before queues) :
    ∃ accepted after, ContextStep subsort observe ⟨.receive, fifoChannel channel, label, accepted⟩ context after := by
  obtain ⟨_, queued⟩ := head_receive_fifo exposed fifo
  have sender : hasParticipant channel.sender before = true := by
    have nonempty : queues (fifoChannel channel) ≠ [] := by simp [queued]
    have queuedSender := hasQueuedSender_of_projected_fifo (fifo (fifoChannel channel)) nonempty
    exact (hasParticipant_split channel.sender before).trans (Bool.or_eq_true_iff.mpr (.inr queuedSender))
  obtain ⟨actual, _, senderPresent, atHead, covariant⟩ := associated.queue_head_of_projection fifo sender queued
  obtain ⟨_, _, _, endpoint, projected, typed⟩ :=
    structural channel.receiver (present_of_exposes exposed (.pending rfl))
  obtain ⟨_, _, _, visible, head⟩ := projected.heads
  obtain rfl := visible.unique exposed
  cases head with
  | pendingReceiver _ seen _ =>
    obtain ⟨_, _, observed, observeProjected, comparison⟩ := typed.heads
    rw [Tree.observes_functional observeProjected seen] at comparison
    cases comparison with
    | receive inputs =>
      obtain ⟨⟨actualLabel, accepted, residual⟩, included, sameLabel, accepts, _⟩ :=
        inputs _ List.mem_cons_self
      change label = actualLabel at sameLabel
      subst actualLabel
      have payload : PayloadSubsort subsort actual accepted :=
        ListRelated.trans (related := subsort) transitive covariant accepts
      obtain ⟨after, moved⟩ := ContextStep.receive_of_endpoint endpoint
        ⟨_, observed, .choose included⟩ senderPresent payload atHead
      exact ⟨accepted, after, moved⟩
  | pendingSender same _ _ => exact (channel.distinct same.symm).elim
  | pendingHidden _ notReceiver _ => exact (notReceiver rfl).elim

variable {localRun : Cfsm.Execution (ContextStep subsort observe)}
variable {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}

omit [DecidableEq Label] in
private theorem first_event_preserving {start later : Nat} {initial : R → Prop}
    {servesHead : Fifo → Prop} (started : initial (globalRun.states start))
    (preserved : ∀ {event before after}, GlobalFifoStep subsort event before after →
      ¬ servesHead event → initial before → initial after)
    (waited : start ≤ later) {action : Fifo}
    (eventually : globalRun.events later = some action) (matched : servesHead action) :
    ∃ i, start ≤ i ∧ i ≤ later ∧ initial (globalRun.states i) ∧
      ∃ event, globalRun.events i = some event ∧ servesHead event := by
  let fires i := ∃ event, globalRun.events i = some event ∧ servesHead event
  obtain ⟨i, fromStart, byLater, fired, earliest⟩ :=
    Cfsm.exists_first_index (holds := fires) (bound := later) ⟨later, waited, Nat.le_refl _, action, eventually, matched⟩
  have within : ∀ offset, start + offset ≤ i → initial (globalRun.states (start + offset)) := by
    intro offset
    induction offset with
    | zero => exact fun _ => started
    | succ offset ih =>
      intro inside
      have earlier : start + offset < i := by omega
      have before := ih (Nat.le_of_lt earlier)
      have moves := globalRun.follows (start + offset)
      cases emitted : globalRun.events (start + offset) with
      | none =>
        rw [emitted] at moves
        exact moves.1.symm ▸ before
      | some event =>
        rw [emitted] at moves
        exact preserved moves (fun same => earliest _ (Nat.le_add_right _ _) earlier ⟨event, emitted, same⟩) before
  refine ⟨i, fromStart, byLater, ?_, fired⟩
  simpa only [Nat.add_sub_of_le fromStart] using within (i - start) (by omega)

private theorem ExecutionCorrespondence.fair_global_channel
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    {i : Nat} {event : Fifo} {next : Context} (enabled : ContextStep subsort observe event (localRun.states i) next) :
    ∃ j, i ≤ j ∧ ∃ action, globalRun.events j = some action ∧
      action.direction = event.direction ∧ action.channel = event.channel := by
  obtain ⟨j, later, actual, emitted, serves⟩ := fair i event next enabled
  obtain ⟨global, fired, related⟩ := replay.global_event emitted
  exact ⟨j, later, global, fired, related.1.symm.trans serves.1, related.2.1.symm.trans serves.2.1⟩

/-- Fairness eventually commits the ready head to a pending send on that
channel, provided the sending endpoint is structurally associated at the
starting cut. Steps before that send preserve the head channel. -/
theorem ExecutionCorrespondence.fair_head_send
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    {start : Nat} {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first : R} {rest : B}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states start) (localRun.states start))
    (exposed : Term.Exposes (globalRun.states start) (.branch (.ready channel) label sorts first rest)) :
    ∃ i, start ≤ i ∧ ∃ message : Msg, ∃ next : R,
      globalRun.events i = some ⟨.send, fifoChannel channel, message⟩ ∧
      globalRun.states (i + 1) = .branch (.pending channel 0) message.1 message.2 next .nil := by
  obtain ⟨_, _, after, enabled⟩ := structural.head_send exposed
  obtain ⟨later, waited, action, eventually, direction, onChannel⟩ := replay.fair_global_channel fair enabled
  let ready (before : R) : Prop := ∃ label' sorts' first' rest',
    Term.Exposes before (.branch (.ready channel) label' sorts' first' rest')
  let servesHead (event : Fifo) := event.direction = .send ∧ event.channel = fifoChannel channel
  have retained {event before after} (moved : GlobalFifoStep subsort event before after)
      (away : ¬ servesHead event) (atHead : ready before) : ready after := by
    obtain ⟨_, _, _, _, head⟩ := atHead
    have preserved := ready_head_step head moved
    rw [ite_eq_right away] at preserved
    exact preserved
  obtain ⟨i, waited, _, ⟨_, _, _, _, stillReady⟩, fired, emitted, matched⟩ :=
    first_event_preserving (initial := ready) (servesHead := servesHead) ⟨_, _, _, _, exposed⟩ retained
      waited eventually ⟨direction, onChannel⟩
  have reduced := ready_head_step stillReady (Cfsm.Execution.event_step emitted)
  rw [ite_eq_left matched] at reduced
  obtain ⟨next, residual⟩ := reduced
  obtain ⟨dir, chan, message⟩ := fired
  obtain ⟨rfl, rfl⟩ := matched
  exact ⟨i, waited, message, next, emitted, residual⟩

/-- Fairness eventually removes the pending head. Before the first receive
on its channel, intervening actions can only advance its continuation. -/
theorem ExecutionCorrespondence.fair_head_receive
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {start : Nat} {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {next : R}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states start) (localRun.states start))
    (exposed : Term.Exposes (globalRun.states start) (.branch (.pending channel 0) label sorts next .nil)) :
    ∃ i, start ≤ i ∧ globalRun.events i = some ⟨.receive, fifoChannel channel, label, sorts⟩ ∧
      Term.Exposes (globalRun.states i) (.branch (.pending channel 0) label sorts (globalRun.states (i + 1)) .nil) := by
  obtain ⟨_, after, enabled⟩ := structural.head_receive (subsort := subsort) transitive (replay.associated start) exposed (replay.projected start)
  obtain ⟨later, waited, action, eventually, direction, onChannel⟩ := replay.fair_global_channel fair enabled
  let pending (before : R) : Prop := ∃ tail, Term.Exposes before (.branch (.pending channel 0) label sorts tail .nil)
  let servesHead (event : Fifo) := event.direction = .receive ∧ event.channel = fifoChannel channel
  have retained {event before after} (moved : GlobalFifoStep subsort event before after)
      (away : ¬ servesHead event) (atHead : pending before) : pending after := by
    obtain ⟨_, head⟩ := atHead
    have preserved := pending_head_step head moved
    rw [ite_eq_right away] at preserved
    exact preserved
  obtain ⟨i, waited, _, ⟨tail, stillPending⟩, fired, emitted, matched⟩ :=
    first_event_preserving (initial := pending) (servesHead := servesHead) ⟨_, exposed⟩ retained
      waited eventually ⟨direction, onChannel⟩
  have reduced := pending_head_step stillPending (Cfsm.Execution.event_step emitted)
  rw [ite_eq_left matched] at reduced
  obtain ⟨message, residual⟩ := reduced
  obtain ⟨dir, chan, payload⟩ := fired
  obtain ⟨rfl, rfl⟩ := matched
  cases message
  exact ⟨i, waited, emitted, residual.symm ▸ stillPending⟩

/-- If every cut retains structural association, a nonterminal global
head eventually completes its receive in a fair context execution. -/
theorem ExecutionCorrespondence.fair_head_completed
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (structural : ∀ i, StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states i) (localRun.states i))
    {start : Nat} {role : Fin n} (present : hasParticipant role (globalRun.states start) = true) :
    ∃ i, start ≤ i ∧ ∃ channel : Channel (Fin n), ∃ label sorts,
      globalRun.events i = some ⟨.receive, fifoChannel channel, label, sorts⟩ ∧
      Term.Exposes (globalRun.states i) (.branch (.pending channel 0) label sorts (globalRun.states (i + 1)) .nil) := by
  obtain ⟨_, _, _, _, projected, _, _⟩ := (replay.associated start).associated role present
  obtain ⟨_, _, _, exposed, root⟩ := projected.heads
  have collect {start' : Nat} (waited : start ≤ start')
      {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {next : R}
      (pending : Term.Exposes (globalRun.states start') (.branch (.pending channel 0) label sorts next .nil)) :
      ∃ i, start ≤ i ∧ ∃ channel : Channel (Fin n), ∃ label sorts,
        globalRun.events i = some ⟨.receive, fifoChannel channel, label, sorts⟩ ∧
        Term.Exposes (globalRun.states i) (.branch (.pending channel 0) label sorts (globalRun.states (i + 1)) .nil) := by
    obtain ⟨i, later, received, removed⟩ :=
      replay.fair_head_receive fair transitive (structural start') pending
    exact ⟨i, Nat.le_trans waited later, channel, label, sorts, received, removed⟩
  have send {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first : R} {rest : B}
      (ready : Term.Exposes (globalRun.states start) (.branch (.ready channel) label sorts first rest)) :
      ∃ i, start ≤ i ∧ ∃ channel : Channel (Fin n), ∃ label sorts,
        globalRun.events i = some ⟨.receive, fifoChannel channel, label, sorts⟩ ∧
        Term.Exposes (globalRun.states i) (.branch (.pending channel 0) label sorts (globalRun.states (i + 1)) .nil) := by
    obtain ⟨i, byStart, message, next, _, after⟩ := replay.fair_head_send fair (structural start) ready
    apply collect (start' := i + 1) (by omega) (channel := channel) (label := message.1)
      (sorts := message.2) (next := next)
    rw [after]
    exact .branch
  cases root with
  | «end» =>
    exfalso
    have inactive {before head : R} (visible : Term.Exposes before head)
        (ended : head = .end) : hasParticipant role before = false := by
      induction visible with
      | «end» => rfl
      | branch => cases ended
      | @unfold _ body _ ih =>
        rw [hasParticipant_split, ← hasActingParticipant_unfold, ← hasQueuedSender_unfold, ← hasParticipant_split]
        exact ih ended
    exact Bool.noConfusion (present.symm.trans (inactive exposed rfl))
  | readyActive | readyHidden => exact send exposed
  | pendingSender | pendingReceiver | pendingHidden => exact collect (Nat.le_refl _) exposed

end Mpst.Scoped.Async.Association
