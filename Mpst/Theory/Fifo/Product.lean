import Mpst.Theory.Fifo.Schedule

namespace Mpst.Cfsm

variable {n : Nat} {Message State LocalState : Type}

theorem Event.key_of_subject_peer {first second : Event n Message}
    (direction : first.direction = second.direction) (subject : first.subject = second.subject)
    (peer : (match first.direction with
      | .send => first.channel.receiver
      | .receive => first.channel.sender) =
        (match second.direction with
        | .send => second.channel.receiver
        | .receive => second.channel.sender)) :
    first.scheduleKey = second.scheduleKey := by
  rcases first with ⟨dir, ⟨sender, receiver, distinct⟩, _⟩
  rcases second with ⟨otherDir, ⟨otherSender, otherReceiver, otherDistinct⟩, _⟩
  change dir = otherDir at direction
  subst otherDir
  cases dir <;> cases subject <;> cases peer <;> rfl

theorem receiveUnique_of_queueSteps {step : Event n Message → State → State → Prop}
    (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after)) :
    ReceiveUnique step := by
  intro state left right channel message other first second
  have firstHead : queues state channel = message :: queues left channel := (tracks first).1
  have secondHead : queues state channel = other :: queues right channel := (tracks second).1
  exact (List.cons.inj (firstHead.symm.trans secondHead)).1

theorem QueueStep.exists_of_enabled (event : Event n Message) (before : Queues n Message)
    (canReceive : event.direction = .receive → ∃ rest, before event.channel = event.message :: rest) :
    ∃ after, QueueStep event before after := by
  have build (contents : List Message)
      (fits : match event.direction with
        | .send => contents = before event.channel ++ [event.message]
        | .receive => before event.channel = event.message :: contents) :
      ∃ after, QueueStep event before after := by
    let after channel := if channel = event.channel then contents else before channel
    refine ⟨after, ?_, fun _ different => by simp [after, different]⟩
    cases direction : event.direction <;> simpa [after, direction] using fits
  cases direction : event.direction with
  | send => exact build (before event.channel ++ [event.message]) (by simp [direction])
  | receive =>
    obtain ⟨rest, head⟩ := canReceive direction
    exact build rest (by simpa [direction] using head)

theorem QueueStep.retain_head {event : Event n Message} {before after : Queues n Message}
    {channel : Channel n} {message : Message} {rest : List Message}
    (move : QueueStep event before after) (head : before channel = message :: rest)
    (other : event.direction = .receive → event.channel ≠ channel) :
    ∃ remaining, after channel = message :: remaining := by
  by_cases same : event.channel = channel
  · cases direction : event.direction with
    | send =>
      have sent : after event.channel = before event.channel ++ [event.message] := by
        simpa only [direction] using move.1
      rw [same, head, List.cons_append] at sent
      exact ⟨_, sent⟩
    | receive => exact (other direction same).elim
  · exact ⟨rest, (move.2 _ (Ne.symm same)).trans head⟩

/-- The queued head persists until a receive on its channel. -/
theorem Execution.retain_head_through {step : Event n Message → State → State → Prop}
    (execution : Execution step) (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    {start stop : Nat} {channel : Channel n} {head : Message} {rest : List Message}
    (queued : queues (execution.states start) channel = head :: rest) (waited : start ≤ stop)
    (unreceived : ∀ i, start ≤ i → i < stop → ∀ message,
      execution.events i ≠ some ⟨.receive, channel, message⟩) :
    ∃ remaining, queues (execution.states stop) channel = head :: remaining := by
  have retained : ∀ offset, start + offset ≤ stop →
      ∃ remaining, queues (execution.states (start + offset)) channel = head :: remaining := by
    intro offset
    induction offset with
    | zero => intro _; exact ⟨rest, queued⟩
    | succ offset ih =>
      intro beforeReceive
      have earlier : start + offset < stop := by omega
      obtain ⟨_, stillQueued⟩ := ih (Nat.le_of_lt earlier)
      have transition := execution.follows (start + offset)
      cases emitted : execution.events (start + offset) with
      | none =>
        simp only [ExecutionStep, emitted] at transition
        exact ⟨_, transition.1.symm ▸ stillQueued⟩
      | some action =>
        simp only [ExecutionStep, emitted] at transition
        apply (tracks transition).retain_head stillQueued
        intro receives same
        obtain ⟨direction, channel', message⟩ := action
        cases receives
        cases same
        exact unreceived _ (Nat.le_add_right _ _) earlier message emitted
  simpa only [Nat.add_sub_of_le waited] using retained (stop - start) (by omega)

/-- If the channel is eventually received from, the first receive on it
consumes the message that was initially at its head. -/
theorem Execution.first_receive_head {step : Event n Message → State → State → Prop}
    (execution : Execution step) (queues : State → Queues n Message)
    (tracks : ∀ {event before after}, step event before after → QueueStep event (queues before) (queues after))
    {start later : Nat} {channel : Channel n} {head consumed : Message} {rest : List Message}
    (queued : queues (execution.states start) channel = head :: rest)
    (waited : start ≤ later) (received : execution.events later = some ⟨.receive, channel, consumed⟩) :
    ∃ j, start ≤ j ∧ j ≤ later ∧ execution.events j = some ⟨.receive, channel, head⟩ := by
  let receivesAt i : Prop := ∃ message, execution.events i = some ⟨.receive, channel, message⟩
  obtain ⟨j, fromStart, before, ⟨message, emitted⟩, earliest⟩ :=
    exists_first_index (holds := receivesAt) (bound := later) ⟨later, waited, Nat.le_refl _, consumed, received⟩
  obtain ⟨_, stillQueued⟩ := execution.retain_head_through queues tracks queued fromStart
    (fun i waited earlier message emitted => earliest i waited earlier ⟨message, emitted⟩)
  have transition := execution.follows j
  simp only [ExecutionStep, emitted] at transition
  have current : queues (execution.states j) channel = message :: queues (execution.states (j + 1)) channel :=
    (tracks transition).1
  obtain rfl := (List.cons.inj (stillQueued.symm.trans current)).1
  exact ⟨j, fromStart, before, emitted⟩

private theorem QueueStep.receive_still_enabled {performed pending : Event n Message}
    {source residual ready : Queues n Message} (first : QueueStep performed source residual)
    (second : QueueStep pending source ready) (different : performed.subject ≠ pending.subject)
    (receive : pending.direction = .receive) :
    ∃ rest, residual pending.channel = pending.message :: rest := by
  have head : source pending.channel = pending.message :: ready pending.channel := by
    simpa only [receive] using second.1
  apply first.retain_head head
  intro direction same
  apply different
  simp only [Event.subject, direction, receive, same]

/-- A FIFO product is persistent if the current control of one participant
determines the direction and peer of every enabled local action. -/
theorem persistent_of_product {step : Event n Message → State → State → Prop}
    (controls : State → Fin n → LocalState) (queues : State → Queues n Message)
    (localStep : Event n Message → LocalState → LocalState → Prop)
    (assemble : ∀ programs buffers, ∃ state, controls state = programs ∧ queues state = buffers)
    (product : ∀ {event before after},
      step event before after ↔
        localStep event (controls before event.subject) (controls after event.subject) ∧
        (∀ role, role ≠ event.subject → controls after role = controls before role) ∧
        QueueStep event (queues before) (queues after))
    (singlePeer : ∀ {first second : Event n Message} {state left right : LocalState},
      first.subject = second.subject → localStep first state left → localStep second state right →
      first.scheduleKey = second.scheduleKey) : Persistent step := by
  intro before after ready performed pending first second unserved
  obtain ⟨localFirst, idle, queueFirst⟩ := product.mp first
  obtain ⟨localSecond, _, queueSecond⟩ := product.mp second
  have different : performed.subject ≠ pending.subject := by
    intro same
    have key := singlePeer same localFirst (by rw [same]; exact localSecond)
    obtain ⟨direction, channel⟩ := Prod.mk.inj key
    refine unserved ⟨direction, channel, ?_⟩
    intro receives
    have firstHead : queues before performed.channel = performed.message :: queues after performed.channel := by
      simpa only [direction, receives] using queueFirst.1
    have secondHead : queues before pending.channel = pending.message :: queues ready pending.channel := by
      simpa only [receives] using queueSecond.1
    rw [channel] at firstHead
    exact (List.cons.inj (firstHead.symm.trans secondHead)).1
  obtain ⟨buffers, buffered⟩ := QueueStep.exists_of_enabled pending (queues after)
    (queueFirst.receive_still_enabled queueSecond different)
  let programs role := if role = pending.subject then controls ready role else controls after role
  obtain ⟨next, state, queue⟩ := assemble programs buffers
  refine ⟨next, product.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [idle _ different.symm, state]
    simpa [programs] using localSecond
  · intro role other
    simp [state, programs, other]
  · rw [queue]
    exact buffered

end Mpst.Cfsm
