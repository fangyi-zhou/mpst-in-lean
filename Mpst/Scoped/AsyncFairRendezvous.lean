import Mpst.Scoped.AsyncFairReplay
import Mpst.Scoped.AsyncHalfCompleteness
import Mpst.Scoped.AsyncRendezvous

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "Runtime" => State (Fin n) Label SortName 0
local notation "Alts" => Branches (Channel (Fin n)) Label SortName 0
local notation "Cfg" => Configuration n Label SortName
local notation "Comm" => Communication (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private theorem initial_selection {label : Label} {sorts : List SortName}
    {runtime : Runtime} : ∀ {rest : Alts} {index : Nat},
    At label sorts runtime index (initialAlternatives rest) →
    ∃ next, initial next = runtime ∧ rest.Selects label sorts next
  | .nil, _, selected => by cases selected
  | .cons _ _ _ rest, _, selected => by
    cases selected with
    | here => exact ⟨_, rfl, .here⟩
    | there chosen =>
      obtain ⟨next, matchesRuntime, inTail⟩ := initial_selection (rest := rest) chosen
      exact ⟨next, matchesRuntime, .there inTail⟩

private theorem initial_exposes {before head : G} (exposed : Term.Exposes before head) :
    Term.Exposes (initial before) (initial head) := by
  induction exposed with
  | «end» => exact .end
  | branch => exact .branch
  | unfold _ ih => exact .unfold (initial_unfold _ ▸ ih)

private theorem compatible_end_of_exposes {before : Runtime}
    {role : Fin n} {related : Runtime → Endpoint n Label SortName → Prop}
    {head : Local.Head (Fin n) Label SortName (Endpoint n Label SortName)}
    (exposed : Term.Exposes before .end) (covered : CompatibleHead role related before head) :
    head = .end := by
  generalize ending : (Term.end : Runtime) = front at exposed
  induction exposed with
  | «end» => cases covered; rfl
  | branch => cases ending
  | unfold _ ih =>
    cases covered with
    | absent => rfl
    | unfold inner => exact ih inner ending

theorem projected_end_of_exposes {global : G} {state : Cfg} (exposes : Term.Exposes global .end)
    (aligned : HalfProjectsConfiguration (initial global) state) (role : Fin n) :
    Local.observes (state.endpoints role) .end := by
  obtain ⟨head, view, _, covered⟩ := (aligned.1 role).heads
  exact compatible_end_of_exposes (initial_exposes exposes) covered ▸ view

private theorem exposed_first_send {before head : Runtime} (exposed : Term.Exposes before head) :
    ∀ {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
      {first : Runtime} {rest : Alternatives (Fin n) Label SortName 0},
    head = .branch (.ready channel) label sorts first rest →
    ∃ sent, Step ⟨.send, ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩⟩ before sent := by
  induction exposed with
  | «end» => intro _ _ _ _ _ impossible; cases impossible
  | branch =>
    intro _ _ _ _ _ shape
    cases shape
    exact ⟨_, .sendHead⟩
  | unfold _ ih =>
    intro _ _ _ _ _ shape
    obtain ⟨_, fired⟩ := ih shape
    exact ⟨_, .unfold fired⟩

private theorem exposed_send_picks {before head after : Runtime} {action : Comm}
    (exposed : Term.Exposes before head) (sent : Step ⟨.send, action⟩ before after) :
    ∀ {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
      {first : G} {rest : Alts},
    action.sender = channel.sender →
    head = initial (.branch channel label sorts first rest) →
    ∃ selected, (Branches.cons label sorts first rest).Selects action.label action.payloads selected ∧
      Step ⟨.receive, action⟩ after (initial selected) := by
  induction exposed generalizing after with
  | «end» => cases sent
  | branch =>
    intro channel label sorts first rest owner shape
    change _ = Term.branch (.ready channel) label sorts (initial first) (initialAlternatives rest) at shape
    cases shape
    cases sent with
    | sendHead => exact ⟨_, .here, .receiveHead⟩
    | sendTail chosen =>
      obtain ⟨selected, same, found⟩ := initial_selection (rest := rest) chosen
      refine ⟨selected, .there found, ?_⟩
      rw [same]
      exact .receiveTail chosen
    | underReady different _ _ _ => exact (different owner).elim
  | unfold _ ih =>
    cases sent with
    | unfold advance => exact ih advance

private theorem projected_unique {run : Exec} {global : Runtime}
    (projected : HalfProjectsConfiguration global (run.states 0))
    {event : FifoEvent n Label SortName} {first second : Endpoint n Label SortName}
    (left : EndpointStep event ((run.states 0).endpoints event.subject) first)
    (right : EndpointStep event ((run.states 0).endpoints event.subject) second) : first = second :=
  (projected.1 event.subject).deterministic Local.observes_functional
    (Local.observes_step_iff.mpr left) (Local.observes_step_iff.mpr right)

private theorem served_receive_eq {event expected : FifoEvent n Label SortName}
    (serves : event.Serves expected) (receive : expected.direction = .receive) : event = expected := by
  obtain ⟨direction, channel, message⟩ := serves
  have equal := message receive
  cases event
  cases expected
  cases direction
  cases channel
  cases equal
  rfl

/-- A fair projected FIFO run can be scheduled to complete the exposed
global communication first. Its chosen label is preserved and its residual
is again projected from the selected continuation with empty queues. -/
theorem fair_rendezvous_at_head {run : Exec} {global : G}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first : G} {rest : Alts}
    (exposed : Term.Exposes global (.branch channel label sorts first rest))
    (aligned : HalfProjectsConfiguration (initial global) (run.states 0)) (fair : run.Fair) :
    ∃ ordered : Exec, ∃ action : Comm, ∃ selected : G,
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Reschedules ordered run ∧
      action.sender = channel.sender ∧ action.receiver = channel.receiver ∧
      (Branches.cons label sorts first rest).Selects action.label action.payloads selected ∧
      ordered.events 0 = some (Event.toCfsm ⟨.send, action⟩) ∧
      ordered.events 1 = some (Event.toCfsm ⟨.receive, action⟩) ∧
      HalfProjectsConfiguration (initial selected) (ordered.states 2) := by
  obtain ⟨_, advance⟩ := exposed_first_send (initial_exposes exposed) rfl
  obtain ⟨_, requested, _⟩ := half_global_step_to_local aligned advance
  obtain ⟨sending, fired, begins, firstSend, serviced, fairs, moves⟩ :=
    fair_start_with_service fair requested (fun _ => projected_unique aligned)
  let action := (Event.ofCfsm fired).communication
  have sendDirection : fired.direction = .send := serviced.1
  have asSend : Event.toCfsm ⟨.send, action⟩ = fired := by
    obtain ⟨direction, _, _⟩ := fired
    cases sendDirection
    rfl
  have sendsTo : action.sender = channel.sender :=
    congrArg Cfsm.Channel.sender serviced.2.1
  have receivesAt : action.receiver = channel.receiver :=
    congrArg Cfsm.Channel.receiver serviced.2.1
  have firstMove : Configuration.step (Event.toCfsm ⟨.send, action⟩) (run.states 0) (sending.states 1) := by
    rw [asSend, ← begins]
    exact Cfsm.Execution.event_step firstSend
  obtain ⟨_, globalSent, projected⟩ := half_local_step_to_global aligned firstMove
  obtain ⟨selected, chosen, receive⟩ := exposed_send_picks (initial_exposes exposed) globalSent sendsTo rfl
  let tail := sending.suffix 1
  obtain ⟨target, requestedReceive, selectedProjection⟩ := half_global_step_to_local projected receive
  obtain ⟨receiving, did, atStart, firstReceive, serves, receivesFair, tailMoves⟩ :=
    fair_start_with_service (run := tail) (fairs.suffix 1) requestedReceive
      (fun _ => projected_unique (run := tail) projected)
  have exactReceive := served_receive_eq serves rfl
  subst did
  have actualReceive := Cfsm.Execution.event_step firstReceive
  rw [atStart] at actualReceive
  have agrees : receiving.states 1 = target :=
    Configuration.step_unique_of (fun first second =>
      projected_unique (run := tail) projected first second) actualReceive requestedReceive
  have firstTrace : sending.traceBefore 1 = [fired] := by
    rw [show 1 = 0 + 1 by rfl, Cfsm.Execution.traceBefore_succ, firstSend]
    rfl
  obtain ⟨ordered, starts, orderedFair, beforeReceiver, common, schedule⟩ :=
    reschedule_suffix tailMoves atStart receivesFair (by rw [firstTrace]; rfl)
  have sendAtZero : ordered.events 0 = some fired := by
    have sent := beforeReceiver.trans firstTrace
    rw [show 1 = 0 + 1 by rfl, Cfsm.Execution.traceBefore_succ] at sent
    cases atZero : ordered.events 0 with
    | none => simp [Cfsm.Execution.traceBefore, atZero] at sent
    | some event =>
      have same : event = fired := by simpa [Cfsm.Execution.traceBefore, atZero] using sent
      exact congrArg some same
  have recvAtOne : ordered.events 1 = some (Event.toCfsm ⟨.receive, action⟩) := by
    have same := congrArg (fun path : Exec => path.events 0) common
    exact same.trans firstReceive
  have selectedAfter : HalfProjectsConfiguration (initial selected) (ordered.states 2) := by
    have same := congrArg (fun path : Exec => path.states 1) common
    exact (same.trans agrees).symm ▸ selectedProjection
  exact ⟨ordered, action, selected, starts.trans begins, orderedFair, schedule.trans moves, sendsTo,
    receivesAt, chosen, asSend.symm ▸ sendAtZero, recvAtOne, selectedAfter⟩

/-- A forced send on an empty channel and its enabled receive can lead a
fair execution. All other endpoints and all queues are left as they were
after the pair, so unrelated channels can contain buffered messages. -/
theorem fair_rendezvous_of_fixed_send {run : Exec} (channel : Cfsm.Channel n)
    (message : Label × List SortName) {senderNext receiverNext : Endpoint n Label SortName}
    (fair : run.Fair) (empty : (run.states 0).queues channel = [])
    (senderUnique : Local.Unambiguous ((run.states 0).endpoints channel.sender))
    (receiverUnique : Local.Unambiguous ((run.states 0).endpoints channel.receiver))
    (send : Local.Step .send channel.receiver message.1 message.2 ((run.states 0).endpoints channel.sender) senderNext)
    (fixed : ∀ {label sorts next}, Local.Step .send channel.receiver label sorts
      ((run.states 0).endpoints channel.sender) next → (label, sorts) = message)
    (receive : Local.Step .receive channel.sender message.1 message.2
      ((run.states 0).endpoints channel.receiver) receiverNext) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Reschedules ordered run ∧
      ordered.events 0 = some ⟨.send, channel, message⟩ ∧ ordered.events 1 = some ⟨.receive, channel, message⟩ ∧
      (ordered.states 2).endpoints channel.sender = senderNext ∧
      (ordered.states 2).endpoints channel.receiver = receiverNext ∧
      (∀ role, role ≠ channel.sender → role ≠ channel.receiver →
        (ordered.states 2).endpoints role = (run.states 0).endpoints role) ∧
      (ordered.states 2).queues = (run.states 0).queues := by
  let sent : Fifo := ⟨.send, channel, message⟩
  obtain ⟨_, enabled⟩ := Configuration.enabled_of_endpoint_step (event := sent) send
    (fun impossible => nomatch impossible)
  obtain ⟨started, emitted, atStart, first, serves, stillFair, firstSchedule⟩ :=
    fair_start_with_service fair enabled (fun owner left right =>
      Local.Unambiguous.step_unique (owner.symm ▸ senderUnique) left right)
  have dispatched := Cfsm.Execution.event_step first
  obtain ⟨direction, sameChannel, _⟩ := serves
  change emitted.direction = .send at direction
  change emitted.channel = channel at sameChannel
  have signature : emitted.message = message := by
    apply fixed (next := (started.states 1).endpoints channel.sender)
    have raw := dispatched.1
    rw [atStart] at raw
    simpa only [EndpointStep, Async.peer, Cfsm.Event.subject, direction, sameChannel] using raw
  have same : emitted = sent := by
    cases emitted
    cases direction
    cases sameChannel
    cases signature
    rfl
  subst emitted
  have senderAfter : (started.states 1).endpoints channel.sender = senderNext :=
    Local.Unambiguous.step_unique senderUnique (atStart ▸ dispatched.1) send
  have receiverIdle : (started.states 1).endpoints channel.receiver = (run.states 0).endpoints channel.receiver :=
    (dispatched.2.1 channel.receiver channel.distinct.symm).trans (congrArg (·.endpoints channel.receiver) atStart)
  have queued : (started.states 1).queues channel = [message] := by
    have appended : (started.states 1).queues channel = (started.states 0).queues channel ++ [message] :=
      dispatched.2.2.1
    rw [appended, atStart, empty, List.nil_append]
  let received : Fifo := ⟨.receive, channel, message⟩
  let tail := started.suffix 1
  have head : EndpointStep received ((tail.states 0).endpoints received.subject) receiverNext :=
    receiverIdle.symm ▸ receive
  obtain ⟨_, enabledReceive⟩ := Configuration.enabled_of_endpoint_step (event := received) head (fun _ => ⟨[], queued⟩)
  have atReceiver : Local.Unambiguous ((tail.states 0).endpoints channel.receiver) :=
    receiverIdle.symm ▸ receiverUnique
  obtain ⟨finishes, event, continues, second, service, finallyFair, secondSchedule⟩ :=
    fair_start_with_service (run := tail) (stillFair.suffix 1) enabledReceive (fun owner left right =>
      Local.Unambiguous.step_unique (owner.symm ▸ atReceiver) left right)
  have exactReceive := served_receive_eq service rfl
  subst event
  have consumed := Cfsm.Execution.event_step second
  have receiverAfter : (finishes.states 1).endpoints channel.receiver = receiverNext :=
    Local.Unambiguous.step_unique atReceiver (continues ▸ consumed.1) head
  have preserved (role : Fin n) (different : role ≠ channel.receiver) :
      (finishes.states 1).endpoints role = (started.states 1).endpoints role :=
    (consumed.2.1 role different).trans (congrArg (·.endpoints role) continues)
  have sameQueues : (finishes.states 1).queues = (run.states 0).queues := by
    funext key
    by_cases active : key = channel
    · subst key
      have taken : (finishes.states 0).queues channel = message :: (finishes.states 1).queues channel :=
        consumed.2.2.1
      rw [continues, show (tail.states 0).queues channel = [message] from queued] at taken
      rw [← (List.cons.inj taken).2, empty]
    · have unchanged := consumed.2.2.2 key active
      rw [continues] at unchanged
      exact unchanged.trans ((dispatched.2.2.2 key active).trans (congrArg (·.queues key) atStart))
  have firstTrace : started.traceBefore 1 = [sent] := by
    rw [show 1 = 0 + 1 by rfl, Cfsm.Execution.traceBefore_succ, first]
    rfl
  obtain ⟨ordered, begins, orderedFair, samePrefix, sameTail, schedule⟩ :=
    reschedule_suffix secondSchedule continues finallyFair (by rw [firstTrace]; rfl)
  have atZero : ordered.events 0 = some sent := by
    have recorded := samePrefix.trans firstTrace
    rw [show 1 = 0 + 1 by rfl, Cfsm.Execution.traceBefore_succ] at recorded
    cases first : ordered.events 0 with
    | none => simp [Cfsm.Execution.traceBefore, first] at recorded
    | some event => simpa [Cfsm.Execution.traceBefore, first] using recorded
  have atOne := (congrArg (fun sequence : Exec => sequence.events 0) sameTail).trans second
  have after : ordered.states 2 = finishes.states 1 := congrArg (fun sequence : Exec => sequence.states 1) sameTail
  refine ⟨ordered, begins.trans atStart, orderedFair, schedule.trans firstSchedule, atZero, atOne, ?_, ?_, ?_, ?_⟩
  · rw [after]
    exact (preserved channel.sender channel.distinct).trans senderAfter
  · exact after ▸ receiverAfter
  · intro role offSender offReceiver
    rw [after, preserved role offReceiver, dispatched.2.1 role offSender, atStart]
  · exact after ▸ sameQueues

/-- Serialize a sequence of communications as send/receive pairs. -/
def rendezvousTrace (trace : List Comm) : List Fifo :=
  trace.flatMap fun action => [(Event.toCfsm ⟨.send, action⟩), (Event.toCfsm ⟨.receive, action⟩)]

private theorem singleton_selected {label chosen : Label} {sorts actual : List SortName} {first after : G}
    (selected : (Branches.cons label sorts first .nil).Selects chosen actual after) :
    chosen = label ∧ actual = sorts ∧ after = first := by
  cases selected with
  | here => exact ⟨rfl, rfl, rfl⟩
  | there impossible => cases impossible

theorem trace_before_rendezvous {run : Exec} {action : Comm}
    (first : run.events 0 = some (Event.toCfsm ⟨.send, action⟩))
    (second : run.events 1 = some (Event.toCfsm ⟨.receive, action⟩)) :
    run.traceBefore 2 = rendezvousTrace [action] := by
  rw [show 2 = 1 + 1 by rfl, Cfsm.Execution.traceBefore_succ, second,
    show 1 = 0 + 1 by rfl, Cfsm.Execution.traceBefore_succ, first]
  rfl

/-- Schedule a prefix of singleton global messages as consecutive
rendezvous. Each role keeps its original actions and the residual
continues from the designated suffix. -/
theorem fair_relay {run : Exec} {continuation : G} (channels : List (Channel (Fin n))) (label : Label)
    (projected : HalfProjectsConfiguration (initial (Global.relay channels label continuation)) (run.states 0))
    (fair : run.Fair) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Reschedules ordered run ∧
      ordered.traceBefore (rendezvousTrace (channels.map (Global.relayMessage (SortName := SortName) label))).length =
        rendezvousTrace (channels.map (Global.relayMessage (SortName := SortName) label)) ∧
      HalfProjectsConfiguration (initial continuation)
        (ordered.states (rendezvousTrace (channels.map (Global.relayMessage (SortName := SortName) label))).length) := by
  induction channels generalizing run with
  | nil => exact ⟨run, rfl, fair, Reschedules.refl run, rfl, projected⟩
  | cons channel remaining ih =>
    let next := Global.relay remaining label continuation
    let expected : Comm := Global.relayMessage (SortName := SortName) label channel
    have head : Term.Exposes (Global.relay (channel :: remaining) label continuation)
        (.branch channel label [] next .nil) := by
      change Term.Exposes (Global.message expected next) _
      cases channel
      exact .branch
    obtain ⟨firstRound, action, selected, begins, firstFair, firstRescheduled, sender, receiver,
      selectedLabel, sent, received, aligned⟩ := fair_rendezvous_at_head head projected fair
    obtain ⟨sameLabel, sameSorts, remainingType⟩ := singleton_selected selectedLabel
    subst selected
    have sameAction : action = expected := by
      cases action
      cases channel
      cases sender
      cases receiver
      cases sameLabel
      cases sameSorts
      rfl
    subst action
    let tail := firstRound.suffix 2
    obtain ⟨replayed, replayStarts, replayFair, replaySchedule, replayTrace, reaches⟩ :=
      ih (run := tail) aligned (firstFair.suffix 2)
    have pair := trace_before_rendezvous sent received
    obtain ⟨ordered, starts, orderedFair, beforeTail, recorded, schedule⟩ :=
      reschedule_suffix replaySchedule replayStarts replayFair (by rw [pair]; rfl)
    let relayTrace := rendezvousTrace (remaining.map (Global.relayMessage (SortName := SortName) label))
    have full : rendezvousTrace ((channel :: remaining).map (Global.relayMessage (SortName := SortName) label)) =
        rendezvousTrace [expected] ++ relayTrace := rfl
    have length : (rendezvousTrace ((channel :: remaining).map (Global.relayMessage (SortName := SortName) label))).length =
        2 + relayTrace.length := by rw [full, List.length_append]; rfl
    refine ⟨ordered, starts.trans begins, orderedFair, schedule.trans firstRescheduled, ?_, ?_⟩
    · rw [length, Cfsm.Execution.traceBefore_add ordered 2 relayTrace.length, beforeTail, pair, recorded,
        replayTrace, full]
    · rw [length]
      have same := congrArg (fun run : Exec => run.states relayTrace.length) recorded
      exact same.symm ▸ reaches

end Mpst.Scoped.Async
