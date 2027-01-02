import Mpst.Scoped.Async.Association.Definition
import Mpst.Scoped.Async.Association.Inversion

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Observe)
open Local.Async (Prunes)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {accepts : List SortName → List SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Alt" => Alternative Label SortName Endpoint
local notation "Action" => Event (Fin n) Label SortName

/-- A receive removes the head for its recipient from the sender's queue. -/
def queueAfterReceive (event : Action) (role : Fin n) (queue : Q) : Q :=
  if role = event.communication.sender then dequeueFor event.communication.receiver queue else queue

omit [DecidableEq Label] in
private theorem queueAfterReceive_congr (event : Action) (role : Fin n) {first last : Q}
    (same : QueueCongruent first last) :
    QueueCongruent (queueAfterReceive event role first) (queueAfterReceive event role last) := by
  by_cases sender : role = event.communication.sender
  · simpa only [queueAfterReceive, ite_eq_left sender] using same.dequeueFor event.communication.receiver
  · simpa only [queueAfterReceive, ite_eq_right sender] using same

omit [DecidableEq Label] in
private theorem queueAfterReceive_keeps_pending {event : Action} {role : Fin n}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {queue tail : Q}
    (receiving : event.direction = .receive) (permitted : PermitsUnderPending event channel)
    (sameSender : role = channel.sender)
    (queued : QueueCongruent queue ((channel.receiver, (label, sorts)) :: tail)) :
    QueueCongruent (queueAfterReceive event role queue)
      ((channel.receiver, (label, sorts)) :: queueAfterReceive event role tail) := by
  apply (queueAfterReceive_congr event role queued).trans
  by_cases sender : role = event.communication.sender
  · have different : channel.receiver ≠ event.communication.receiver := by
      intro receiver
      have same : Global.channel event.communication = channel := by
        have senderEq := sender.symm.trans sameSender
        cases channel
        cases event
        rename_i message
        cases message
        simp_all [Global.channel]
      exact (permitted.resolve_left (by simp [receiving])) same
    simp only [queueAfterReceive, ite_eq_left sender]
    rw [dequeueFor_other (first := (channel.receiver, (label, sorts))) different]
    exact .refl
  · simp only [queueAfterReceive, ite_eq_right sender]
    exact .refl

theorem Projects.ready_empty_of_menu {role : Fin n} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : Alternatives (Fin n) Label SortName 0}
    {queue : Q} {menu : List Alt}
    (matched : MenuMatches (fun global endpoint => Projects observe role global queue endpoint)
      menu (.cons label sorts first rest))
    (empty : hasQueuedSender role (.branch (.ready channel) label sorts first rest) = false) :
    queue = [] := by
  cases matched with
  | cons next _ => exact next.heads.2.1 (hasQueuedSender_ready_first empty)

/-- A receive keeps every other endpoint's projected type. It removes
the projected FIFO head from the sender's queue and preserves other queues. -/
theorem Projects.receive_other {role : Fin n} {event : Action} {before after : R}
    {queue : Q} {localType : Endpoint} (projected : Projects observe role before queue localType)
    (moved : StepWith accepts event before after) (receiving : event.direction = .receive)
    (other : role ≠ event.communication.receiver) :
    Projects observe role after (queueAfterReceive event role queue) localType := by
  revert queue localType
  refine StepWith.rec
    (motive_1 := fun event before after _ =>
      event.direction = .receive → role ≠ event.communication.receiver →
      ∀ {queue localType}, Projects observe role before queue localType →
        Projects observe role after (queueAfterReceive event role queue) localType)
    (motive_2 := fun event discard before after _ =>
      event.direction = .receive → role ≠ event.communication.receiver → discard = false →
      ∀ {queue : Q} {menu : List Alt},
        MenuMatches (fun global endpoint => Projects observe role global queue endpoint) menu before →
        MenuMatches (fun global endpoint => Projects observe role global (queueAfterReceive event role queue) endpoint) menu after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved receiving other
  · intro _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro _ message _ other queue localType projects
    obtain ⟨_, _, _, exposed, viewed⟩ := projects.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases viewed with
    | pendingSender sender queued next =>
      change role = message.sender at sender
      exact next.queue_congr (by simpa [queueAfterReceive, sender, Global.channel] using
        (queueAfterReceive_congr ⟨.receive, message⟩ role queued))
    | pendingReceiver receiver _ _ => exact (other receiver).elim
    | pendingHidden sender _ next =>
      change role ≠ message.sender at sender
      simpa [queueAfterReceive, sender] using next
  · intro _ _ _ _ ih receives other _ _ projected
    exact ih receives other projected.unfold
  · intro label sorts first rest event channel nextFirst nextRest different steps ih receives other queue localType projected
    have full := StepWith.underReady different steps
    obtain ⟨inactive, _, _, exposed, viewed⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    have noAction := fun off => inactive (full.receive_preserves_acting_others receives other ▸ off)
    cases viewed with
    | readyActive participates visible order paired =>
      have pairedAfter := ih receives other rfl paired
      exact .of_head noAction (Projects.ready_empty_of_menu pairedAfter) .branch (.readyActive participates visible order pairedAfter)
    | readyHidden sender receiver paired merged =>
      have pairedAfter := ih receives other rfl paired
      exact .of_head noAction (Projects.ready_empty_of_menu pairedAfter) .branch (.readyHidden sender receiver pairedAfter merged)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro first nextFirst label sorts event channel permitted steps ih receives other queue localType projected
    have full := StepWith.underPending (label := label) (sorts := sorts) permitted steps
    obtain ⟨inactive, _, _, exposed, viewed⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    have noAction := fun off => inactive (full.receive_preserves_acting_others receives other ▸ off)
    cases viewed with
    | pendingSender sender queued child =>
      have noQueue : hasQueuedSender role (.branch (.pending channel 0) label sorts nextFirst .nil) = false →
          queueAfterReceive event role queue = [] := by
        intro impossible
        simp [hasQueuedSender_pending, sender] at impossible
      exact .of_head noAction noQueue .branch
        (.pendingSender sender (queueAfterReceive_keeps_pending receives permitted sender queued) (ih receives other child))
    | pendingReceiver receiver visible child =>
      have notSender : role ≠ channel.sender := fun sender => channel.distinct (sender.symm.trans receiver)
      have next := ih receives other child
      refine .of_head noAction ?_ .branch (.pendingReceiver receiver visible next)
      intro empty
      exact next.heads.2.1 (by simpa [hasQueuedSender_pending, notSender] using empty)
    | pendingHidden sender receiver child =>
      have next := ih receives other child
      refine .of_head noAction ?_ .branch (.pendingHidden sender receiver next)
      intro empty
      exact next.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
  · intros
    cases ‹MenuMatches _ _ _›
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ ihFirst ihRest receives other keeps _ _ paired
    cases paired with
    | cons first rest => exact .cons (ihFirst receives other first) (ihRest receives other keeps rest)
  · intro _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible

omit [DecidableEq Label] in
/-- The queue update depends on the channel. Local and global receives
may advertise different payload types on that channel. -/
theorem ContextStep.receive_queues_congr {subsort : SortName → SortName → Prop}
    {before after : TypingContext n Label SortName Endpoint} {localEvent : FifoEvent n Label SortName}
    {globalEvent : Action}
    (moved : ContextStep subsort observe localEvent before after) (receives : localEvent.direction = .receive)
    (sameChannel : localEvent.channel = globalEvent.toCfsm.channel) (role : Fin n) :
    QueueCongruent (after.queues role) (queueAfterReceive globalEvent role (before.queues role)) := by
  obtain ⟨payloads, _, queued⟩ := moved.queued
  have same := SenderQueues.receive_dequeueFor queued receives role
  change QueueCongruent (after.queues role)
    (if role = localEvent.channel.sender then dequeueFor localEvent.channel.receiver (before.queues role)
      else before.queues role) at same
  rw [sameChannel] at same
  exact same

/-- Matched receives preserve an entry associated at a nonreceiving role. -/
theorem RoleAssociated.receive_other
    {subsort : SortName → SortName → Prop} {Projected : Type}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {before after : TypingContext n Label SortName Endpoint} {global residual : R}
    {localEvent : FifoEvent n Label SortName} {globalEvent : Action}
    {role : Fin n} (associated : RoleAssociated subsort observe projectionObserve global before role)
    (localStep : ContextStep subsort observe localEvent before after)
    (globalStep : StepWith accepts globalEvent global residual)
    (receives : localEvent.direction = .receive) (compared : EventSubtype subsort localEvent globalEvent.toCfsm)
    (other : role ≠ globalEvent.communication.receiver) :
    RoleAssociated subsort observe projectionObserve residual after role := by
  obtain ⟨entry, queue, endpoint, found, projected, subtypeQueue, subtypeEndpoint⟩ := associated
  have globalReceives : globalEvent.direction = .receive := compared.1.symm.trans receives
  have subject : localEvent.subject = globalEvent.communication.receiver := by
    rw [compared.subject_eq subsort, Event.toCfsm_subject, Event.subject, globalReceives]
  have sameEndpoint := localStep.unchanged role (fun same => other (same.trans subject))
  cases final : after role with
  | none =>
    have sameDomain := localStep.same_domain subsort observe role
    simp [found, final] at sameDomain
  | some next =>
    have equalType : next.2 = entry.2 := by simpa [TypingContext.endpoint, found, final] using sameEndpoint
    have nextQueue := localStep.receive_queues_congr receives compared.2.1 role
    have actual : QueueCongruent next.1 (queueAfterReceive globalEvent role entry.1) := by
      simpa [TypingContext.queues, found, final] using nextQueue
    have related : SenderQueueSubtype subsort (queueAfterReceive globalEvent role entry.1)
        (queueAfterReceive globalEvent role queue) := by
      by_cases sender : role = globalEvent.communication.sender
      · simpa only [queueAfterReceive, ite_eq_left sender] using
          subtypeQueue.dequeueFor subsort globalEvent.communication.receiver
      · simpa only [queueAfterReceive, ite_eq_right sender] using subtypeQueue
    exact ⟨next, _, endpoint, final, projected.receive_other globalStep globalReceives other,
      related.congr subsort actual .refl, equalType.symm ▸ subtypeEndpoint⟩

/-- After matched receives, every remaining role other than the receiver
still has an associated endpoint and queue. -/
theorem AssociatedContext.receive_preserves_other_roles
    {subsort : SortName → SortName → Prop} {Projected : Type}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {before after : TypingContext n Label SortName Endpoint} {global residual : R}
    {localEvent : FifoEvent n Label SortName} {globalEvent : Action}
    (associated : AssociatedContext subsort observe projectionObserve global before)
    (localStep : ContextStep subsort observe localEvent before after)
    (globalStep : StepWith accepts globalEvent global residual)
    (receives : localEvent.direction = .receive) (compared : EventSubtype subsort localEvent globalEvent.toCfsm)
    {role : Fin n} (other : role ≠ globalEvent.communication.receiver)
    (remaining : hasParticipant role residual = true) :
    RoleAssociated subsort observe projectionObserve residual after role := by
  have present : hasParticipant role global = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    cases (globalStep.preserves_absent role absent).symm.trans remaining
  exact (associated.associated role present).receive_other localStep globalStep receives compared other

theorem RoleAssociated.idle_of_absent
    {subsort : SortName → SortName → Prop} {Projected : Type}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {global : R} {context : TypingContext n Label SortName Endpoint} {role : Fin n}
    {entry : ContextEntry n Label SortName Endpoint}
    (associated : RoleAssociated subsort observe projectionObserve global context role)
    (off : hasParticipant role global = false) (found : context role = some entry)
    (prunable : ∃ tree, Prunes .send observe entry.2 tree) : entry.1 = [] ∧ observe entry.2 .end := by
  obtain ⟨original, queue, endpoint, visible, projected, queueSubtype, typed⟩ := associated
  obtain rfl := Option.some.inj (found.symm.trans visible)
  obtain ⟨tree, pruning⟩ := prunable
  have ⟨inactive, empty⟩ := Bool.or_eq_false_iff.mp (hasParticipant_split role global ▸ off)
  obtain ⟨finished, noMessages, _⟩ := projected.heads
  exact ⟨(noMessages empty ▸ queueSubtype : SenderQueueSubtype subsort entry.1 []).eq_nil subsort,
    typed.observes_end subsort pruning (finished inactive)⟩

/-- Nonreceivers outside the residual protocol have idle context entries,
including a sender whose final queued message was just consumed. -/
theorem AssociatedContext.receive_idle_others
    {subsort : SortName → SortName → Prop} {Projected : Type}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    {before after : TypingContext n Label SortName Endpoint} {global residual : R}
    {localEvent : FifoEvent n Label SortName} {globalEvent : Action}
    (associated : AssociatedContext subsort observe projectionObserve global before)
    (localStep : ContextStep subsort observe localEvent before after)
    (globalStep : StepWith accepts globalEvent global residual)
    (receives : localEvent.direction = .receive) (compared : EventSubtype subsort localEvent globalEvent.toCfsm)
    {role : Fin n} (other : role ≠ globalEvent.communication.receiver)
    (off : hasParticipant role residual = false) {entry : ContextEntry n Label SortName Endpoint}
    (found : after role = some entry) (prunable : ∃ tree, Prunes .send observe entry.2 tree) :
    entry.1 = [] ∧ observe entry.2 .end := by
  by_cases present : hasParticipant role global = true
  · exact ((associated.associated role present).receive_other localStep globalStep receives compared other).idle_of_absent
      off found prunable
  · have absent := Bool.eq_false_iff.mpr present
    have globalReceives : globalEvent.direction = .receive := compared.1.symm.trans receives
    have subject : localEvent.subject = globalEvent.communication.receiver := by
      rw [compared.subject_eq subsort, Event.toCfsm_subject, Event.subject, globalReceives]
    have sameType := localStep.unchanged role (fun same => other (same.trans subject))
    cases original : before role with
    | none =>
      have sameDomain := localStep.same_domain subsort observe role
      simp [original, found] at sameDomain
    | some initial =>
      have ⟨empty, ended⟩ := associated.idleOutside role absent initial original
      have equalType : entry.2 = initial.2 := by simpa [TypingContext.endpoint, found, original] using sameType
      have queues := localStep.receive_queues_congr receives compared.2.1 role
      have remainsEmpty : queueAfterReceive globalEvent role [] = ([] : Q) := by
        simp only [queueAfterReceive]
        split <;> rfl
      refine ⟨QueueCongruent.eq_nil ?_ rfl, equalType.symm ▸ ended⟩
      simpa [TypingContext.queues, original, found, empty, remainsEmpty] using queues

end Mpst.Scoped.Async.Association
