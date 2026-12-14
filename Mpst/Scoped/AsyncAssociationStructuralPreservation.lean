import Mpst.Scoped.AsyncAssociationHeadProgress

namespace Mpst.Scoped.Async.Association

open Local (Observe)
open Local.Async (SyncSubSubsort Tree)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifo" => FifoEvent n Label SortName

omit [DecidableEq Label] in
private theorem present_before {before after : R} {role : Fin n} {event : Fifo}
    (moved : GlobalFifoStep subsort event before after) (remaining : hasParticipant role after = true) :
    hasParticipant role before = true := by
  apply Bool.eq_true_of_ne_false
  intro absent
  exact Bool.noConfusion (remaining.symm.trans (StepWith.preserves_absent moved role absent))

/-- A matched receive leaves every other endpoint structurally related
to its projection. The sender's projected queue consumes one entry. -/
theorem StructurallyAssociated.receive_other
    {before after : R} {context residual : Context} {localEvent globalEvent : Fifo} {role : Fin n}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (localStep : ContextStep subsort observe localEvent context residual)
    (globalStep : GlobalFifoStep subsort globalEvent before after)
    (compared : EventSubtype subsort localEvent globalEvent)
    (receiving : globalEvent.direction = .receive)
    (other : role ≠ globalEvent.channel.receiver) (remaining : hasParticipant role after = true) :
    RoleStructurallyAssociated (subsort := subsort) (observe := observe) after residual role := by
  obtain ⟨entry, queue, tree, found, projection, typed⟩ := structural role (present_before globalStep remaining)
  have different : role ≠ localEvent.subject := by
    rw [compared.subject_eq subsort, Cfsm.Event.subject, receiving]
    exact other
  exact ⟨entry, _, tree, (localStep.unchanged role different).trans found,
    projection.receive_other globalStep receiving other, typed⟩

/-- The receiving endpoint of a matched receive remains structurally
related to its projection. The projected cut consumes its first input. -/
theorem StructurallyAssociated.receive_receiver
    {before after : R} {context residual : Context} {localEvent globalEvent : Fifo}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (functional : observe.Functional)
    (unique : ∀ {endpoint head}, context.endpoint globalEvent.channel.receiver = some endpoint →
      observe endpoint head → (head.alternatives.map Local.Alternative.label).Nodup)
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (localStep : ContextStep subsort observe localEvent context residual)
    (globalStep : GlobalFifoStep subsort globalEvent before after)
    (compared : EventSubtype subsort localEvent globalEvent)
    (receiving : globalEvent.direction = .receive)
    (distinct : before.distinctLabels) (fifo : QueueProjection before queues)
    (remaining : hasParticipant globalEvent.channel.receiver after = true) :
    RoleStructurallyAssociated (subsort := subsort) (observe := observe) after residual
      globalEvent.channel.receiver := by
  have localReceives : localEvent.direction = .receive := compared.1.trans receiving
  have subject : localEvent.subject = globalEvent.channel.receiver := by
    rw [compared.subject_eq subsort, Cfsm.Event.subject, receiving]
  have peer : Async.peer localEvent = globalEvent.channel.sender := by
    simpa only [Async.peer, localReceives] using congrArg Cfsm.Channel.sender compared.2.1
  obtain ⟨entry, queue, tree, found, projection, typed⟩ :=
    structural globalEvent.channel.receiver (present_before globalStep remaining)
  obtain ⟨source, next, prior, afterStep, head, seen, chosen⟩ := localStep.endpoints
  rw [subject] at prior afterStep
  obtain rfl := Option.some.inj (prior.symm.trans found)
  rw [localReceives, peer] at chosen
  obtain ⟨_, _, atSource, atTree, heads⟩ := typed.heads
  rw [functional seen atSource] at chosen
  obtain ⟨queuedAfter, dequeued, _⟩ := step_projects_queues globalStep fifo
  have contents : queues globalEvent.channel = globalEvent.message :: queuedAfter globalEvent.channel := by
    simpa only [Event.toCfsm_ofCfsm, receiving] using dequeued.1
  cases heads with
  | «end» | send _ => cases chosen
  | receive included =>
    cases chosen with
    | choose selected =>
      have input := Local.Async.InputContext.target (accepts := fun _ _ => True) atTree (fun _ _ => trivial)
      have fifoHead := contents ▸ fifo globalEvent.channel
      obtain ⟨updated, projectedAfter, cut⟩ := projection.receive_receiver
        (by simpa only [Event.toCfsm_ofCfsm] using fifoHead) input globalStep receiving distinct
      have target := Local.Async.ReceiveContext.target_step Tree.observes _ _ _ Tree.observes_functional cut atTree
      obtain ⟨alt, offered, label, _, continuation⟩ := included _ target
      have same := Local.Alternative.eq_of_label (unique found atSource) offered selected
        (label.symm.trans compared.2.2.1.symm)
      have sameNext : alt.next = next := congrArg Local.Alternative.next same
      exact ⟨next, queue, updated, afterStep, projectedAfter, sameNext ▸ continuation⟩

/-- A matched receive preserves structural association for the entire
context. -/
theorem StructurallyAssociated.receive
    {before after : R} {context residual : Context} {localEvent globalEvent : Fifo}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (functional : observe.Functional)
    (unique : ∀ {role endpoint head}, context.endpoint role = some endpoint →
      observe endpoint head → (head.alternatives.map Local.Alternative.label).Nodup)
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (localStep : ContextStep subsort observe localEvent context residual)
    (globalStep : GlobalFifoStep subsort globalEvent before after)
    (compared : EventSubtype subsort localEvent globalEvent)
    (receiving : globalEvent.direction = .receive)
    (distinct : before.distinctLabels) (fifo : QueueProjection before queues) :
    StructurallyAssociated (subsort := subsort) (observe := observe) after residual := by
  intro role remaining
  by_cases receiver : role = globalEvent.channel.receiver
  · subst role
    exact structural.receive_receiver functional unique localStep globalStep compared receiving distinct fifo remaining
  · exact structural.receive_other localStep globalStep compared receiving receiver remaining

/-- After a matched send, the projections of roles outside its channel
widen structurally. Their local endpoints can keep their previous types. -/
theorem StructurallyAssociated.send_bystander
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {before after : R} {context residual : Context} {event : Fifo} {role : Fin n}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (localStep : ContextStep subsort observe event context residual)
    (globalStep : GlobalFifoStep subsort event before after)
    (distinct : before.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) before)
    (sending : event.direction = .send)
    (otherSender : role ≠ event.channel.sender) (otherReceiver : role ≠ event.channel.receiver)
    (remaining : hasParticipant role after = true) :
    RoleStructurallyAssociated (subsort := subsort) (observe := observe) after residual role := by
  obtain ⟨entry, queue, tree, found, projection, typed⟩ := structural role (present_before globalStep remaining)
  have labels := projection.distinct_labels (ListRelated.refl reflexive) distinct balanced
  obtain ⟨updated, projectedAfter, widened, _⟩ :=
    projection.send_bystander labels globalStep sending otherSender otherReceiver
  have different : role ≠ event.subject := by
    rw [Cfsm.Event.subject, sending]
    exact otherSender
  have related := SyncSubSubsort.of_sync subsort reflexive widened.sync
  exact ⟨entry, queue, updated, (localStep.unchanged role different).trans found, projectedAfter,
    typed.trans subsort Tree.observes_functional transitive related⟩

/-- After a matched send, the receiving endpoint keeps its structural
subtype. The new pending payload narrows the corresponding projected
input, which widens its type by contravariance. -/
theorem StructurallyAssociated.send_receiver
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {before after : R} {context residual : Context} {message : Communication (Fin n) Label SortName}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) before context)
    (localStep : ContextStep subsort observe (Event.mk .send message).toCfsm context residual)
    (globalStep : SubsortedStep subsort ⟨.send, message⟩ before after)
    (distinct : before.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) before)
    (fifo : QueueProjection before queues) (remaining : hasParticipant message.receiver after = true) :
    RoleStructurallyAssociated (subsort := subsort) (observe := observe) after residual message.receiver := by
  let event := (Event.mk .send message).toCfsm
  obtain ⟨entry, queue, tree, found, projection, typed⟩ :=
    structural message.receiver (present_before (event := event) globalStep remaining)
  have labels := projection.distinct_labels (ListRelated.refl reflexive) distinct balanced
  obtain ⟨updated, projectedAfter, widened, _⟩ :=
    projection.send_receiver_edit labels globalStep (fifo event.channel)
  have same := localStep.unchanged message.receiver message.distinct.symm
  let edit := Local.Async.queuedReceivePayload subsort message.label message.payloads
  have narrowed := Tree.editReceiveAt_supertype subsort reflexive message.sender edit
    (Local.Async.queuedReceivePayload_subsort subsort reflexive message.label message.payloads)
    (some (queues event.channel).length) tree
  have typedAfter := typed.trans subsort Tree.observes_functional transitive narrowed
  have wider := SyncSubSubsort.of_sync subsort reflexive widened.sync
  exact ⟨entry, queue, updated, same.trans found, projectedAfter,
    typedAfter.trans subsort Tree.observes_functional transitive wider⟩

end Mpst.Scoped.Async.Association
