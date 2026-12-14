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

/-- A structurally associated sender matches the local send at the
head of its projected endpoint. Lifting that cancellation gives a
global step preserving both structural and asynchronous association. -/
theorem StructurallyAssociated.send_complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {context residual : Context} {message : Communication (Fin n) Label SortName}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (initial : ∀ {role source}, context.endpoint role = some source → valid source)
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) global context)
    (associated : AssociatedContext subsort observe Tree.observes global context)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm context residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ after, SubsortedStep subsort ⟨.send, message⟩ global after ∧
      StructurallyAssociated (subsort := subsort) (observe := observe) after residual ∧
      AssociatedContext subsort observe Tree.observes after residual := by
  let event := (Event.mk .send message).toCfsm
  have present : hasParticipant message.sender global = true :=
    IdleOutside.subject_participates subsort observe functional associated.idleOutside moved
  obtain ⟨source, queue, tree, found, projection, typed⟩ := structural message.sender present
  obtain ⟨current, next, prior, afterStep, head, seen, chosen⟩ := moved.endpoints
  change context.endpoint message.sender = some current at prior
  change residual.endpoint message.sender = some next at afterStep
  change Local.Head.Step .send message.receiver message.label message.payloads head next at chosen
  obtain rfl := Option.some.inj (prior.symm.trans found)
  obtain ⟨_, _, atSource, atTree, heads⟩ := typed.heads
  rw [functional seen atSource] at chosen
  have labels := projection.distinct_labels (ListRelated.refl reflexive) distinct balanced
  have nextValid := moved.valid_endpoints functional progress initial afterStep
  have afterPrunes {role : Fin n} {entry : ContextEntry n Label SortName Endpoint}
      (present : residual role = some entry) : ∃ tree, Local.Async.Prunes .send observe entry.2 tree :=
    Local.Async.Prunes.exists_of_progress progress .send
      (moved.valid_endpoints functional progress initial (role := role)
        (by simp [TypingContext.endpoint, present]))
  cases heads with
  | «end» | receive _ => cases chosen
  | send included =>
    cases chosen with
    | choose selected =>
      obtain ⟨alt, offered, sameLabel, payload, continuation⟩ := included _ selected
      obtain ⟨unique, validChildren⟩ := labels.heads atTree
      have cut : Local.Async.SendContextWith subsort Tree.observes message.receiver message.label message.payloads
          (fun _ _ => False) [] tree alt.next :=
        .send atTree unique offered sameLabel.symm payload
      obtain ⟨after, updated, step, projectedAfter, _, widened⟩ :=
        projection.send_of_cancellation reflexive cut (validChildren alt offered) distinct balanced (fifo event.channel)
      have structuralNext := continuation.trans subsort Tree.observes_functional transitive
        (SyncSubSubsort.of_sync subsort reflexive widened.sync)
      have sender : RoleStructurallyAssociated (subsort := subsort) (observe := observe) after residual message.sender :=
        ⟨next, _, updated, afterStep, projectedAfter, structuralNext⟩
      have structuralAfter : StructurallyAssociated (subsort := subsort) (observe := observe) after residual := by
        intro role remaining
        by_cases isSender : role = message.sender
        · subst role
          exact sender
        · by_cases isReceiver : role = message.receiver
          · subst role
            exact structural.send_receiver reflexive transitive moved step distinct balanced fifo remaining
          · exact structural.send_bystander reflexive transitive moved
              (by simpa only [GlobalFifoStep, Event.ofCfsm_toCfsm] using step) distinct balanced rfl
              isSender isReceiver remaining
      obtain ⟨entry, originalQueue, _, atEntry, originalProjection, queueSubtype, _⟩ :=
        associated.associated message.sender present
      have sameQueues : QueueCongruent queue originalQueue := by
        apply (queueCongruent_iff_messagesFor_eq _ _).mpr
        intro recipient
        by_cases self : recipient = message.sender
        · subst recipient
          rw [projection.no_self_messages (fifo event.channel), originalProjection.no_self_messages (fifo event.channel)]
        · let channel : Cfsm.Channel n := ⟨message.sender, recipient, Ne.symm self⟩
          exact (projection.agrees_on_channel (fifo channel)).trans
            (originalProjection.agrees_on_channel (fifo channel)).symm
      have sameEndpoint := (Local.HalfSub.refl progress nextValid).sync.async functional functional
      have asyncNext := (Local.Async.AsyncSubSubsort.of_existing subsort reflexive sameEndpoint).transport_right
        subsort Tree.observes_functional transitive structuralNext
      have senderAfter := RoleAssociated.of_send reflexive moved atEntry afterStep
        (queueSubtype.congr subsort .refl sameQueues) projectedAfter .refl asyncNext
      exact ⟨after, step, structuralAfter,
        associated.send_preserves_of_sender reflexive transitive moved step distinct balanced fifo afterPrunes senderAfter⟩

/-- A context step from a structurally associated cut has a global
match preserving both endpoint relations. -/
theorem StructurallyAssociated.complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Local.Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {context residual : Context} {event : Fifo}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (initial : ∀ {role source}, context.endpoint role = some source → valid source)
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) global context)
    (associated : AssociatedContext subsort observe Tree.observes global context)
    (moved : ContextStep subsort observe event context residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ globalEvent after, SubsortedStep subsort globalEvent global after ∧
      EventSubtype subsort event globalEvent.toCfsm ∧
      AssociatedContext subsort observe Tree.observes after residual ∧
      StructurallyAssociated (subsort := subsort) (observe := observe) after residual := by
  cases direction : event.direction with
  | receive =>
    obtain ⟨globalEvent, after, step, compared, associatedAfter⟩ :=
      associated.receive_complete functional progress initial moved direction fifo distinct
    have unique {role source head} (present : context.endpoint role = some source) (seen : observe source head) :
        (head.alternatives.map Local.Alternative.label).Nodup := by
      obtain ⟨_, observed, labels, _⟩ := progress source (initial present)
      exact functional observed seen ▸ labels
    have receives : globalEvent.toCfsm.direction = .receive := compared.1.symm.trans direction
    have globalStep : GlobalFifoStep subsort globalEvent.toCfsm global after := by
      simpa only [GlobalFifoStep, Event.ofCfsm_toCfsm] using step
    exact ⟨globalEvent, after, step, compared, associatedAfter,
      structural.receive functional unique moved globalStep compared receives distinct fifo⟩
  | send =>
    let globalEvent := Event.mk .send (Event.ofCfsm event).communication
    have same : globalEvent.toCfsm = event := by
      cases event with
      | mk direction channel message =>
        cases direction
        · rfl
    have observes (source : Endpoint) (holds : valid source) :
        ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
      obtain ⟨head, seen, _, children⟩ := progress source holds
      exact ⟨head, seen, children⟩
    obtain ⟨after, step, structuralAfter, associatedAfter⟩ :=
      structural.send_complete reflexive transitive functional observes initial associated
        (same.symm ▸ moved) distinct balanced fifo
    refine ⟨globalEvent, after, step, ?_, associatedAfter, structuralAfter⟩
    rw [same]
    exact ⟨rfl, rfl, rfl, by rw [direction]; exact ListRelated.refl reflexive _⟩

end Mpst.Scoped.Async.Association
