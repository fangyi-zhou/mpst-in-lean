import Mpst.Process.Async.ExecutionPath
import Mpst.Scoped.Async.Subtyping.Soundness

namespace Mpst.Process.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "Network" => Configuration n Label Value
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "ProcEvent" => Event n Label Value
local notation "ProcStep" => Configuration.step (n := n) (Label := Label) (Value := Value)

private theorem WaitsFor.step_direction_peer {program after : Proc (Fin n) Label Value 0}
    {peer other : Fin n} {message : Message Label Value} {direction : Direction}
    (waiting : WaitsFor program peer) (move : Step other message direction program after) :
    direction = .receive ∧ other = peer := by
  obtain ⟨_, exposed⟩ := waiting
  have action := exposed.step_iff.mp move
  cases action
  exact ⟨rfl, rfl⟩

theorem MayAct.of_network_step {network next : Network} {event : ProcEvent}
    (move : ProcStep event network next) :
    MayAct (network.programs event.subject) event.direction (Scoped.Async.peer event.erase) :=
  ⟨[], _, _, _, .empty, move.1⟩

private theorem MayAct.before_step {network next : Network} {event : ProcEvent}
    {role peer : Fin n} {direction : Direction}
    (move : ProcStep event network next) (acts : MayAct (next.programs role) direction peer) :
    MayAct (network.programs role) direction peer := by
  by_cases active : role = event.subject
  · subst role
    obtain ⟨trace, current, message, after, steps, action⟩ := acts
    exact ⟨(event.direction, Scoped.Async.peer event.erase, event.message) :: trace, current, message, after,
      .cons move.1 steps, action⟩
  · rwa [move.2.1 role active] at acts

theorem MayAct.before_run {network next : Network} {trace : List ProcEvent}
    {role peer : Fin n} {direction : Direction}
    (run : Run ProcStep trace network next) (acts : MayAct (next.programs role) direction peer) :
    MayAct (network.programs role) direction peer := by
  induction run with
  | empty => exact acts
  | cons move _ ih => exact (ih acts).before_step move

private theorem remains_empty_of_no_send {network next : Network} {trace : List ProcEvent} {channel : Cfsm.Channel n}
    (run : Run ProcStep trace network next) (empty : network.queues channel = [])
    (noSend : ¬ MayAct (network.programs channel.sender) .send channel.receiver) :
    next.queues channel = [] := by
  induction run with
  | empty => exact empty
  | @cons event first middle last remaining moved _ ih =>
    apply ih ?_ (fun action => noSend (action.before_step moved))
    by_cases onChannel : channel = event.channel
    · subst channel
      cases direction : event.direction with
      | send =>
        have acts := MayAct.of_network_step moved
        have send : MayAct (first.programs event.channel.sender) .send event.channel.receiver := by
          simpa [Cfsm.Event.subject, Scoped.Async.peer, Event.erase, direction] using acts
        exact (noSend send).elim
      | receive =>
        have queued := moved.2.2.1
        simp only [direction, empty] at queued
        cases queued
    · exact (moved.2.2.2 _ onChannel).trans empty

private def BlockedHead (network : Network) (channel : Cfsm.Channel n) (message : Message Label Value) : Prop :=
  (∃ rest, network.queues channel = message :: rest) ∧
  WaitsFor (network.programs channel.receiver) channel.sender ∧
  ∀ next, ¬ Step channel.sender message .receive (network.programs channel.receiver) next

private theorem BlockedHead.no_receive {network next : Network} {channel : Cfsm.Channel n}
    {message other : Message Label Value} (blocked : BlockedHead network channel message)
    (move : ProcStep ⟨.receive, channel, other⟩ network next) : False := by
  obtain ⟨⟨rest, queued⟩, _, cannot⟩ := blocked
  have received : network.queues channel = other :: next.queues channel := move.2.2.1
  obtain rfl := (List.cons.inj (received.symm.trans queued)).1
  exact cannot _ move.1

private theorem BlockedHead.after_step {network next : Network} {channel : Cfsm.Channel n}
    {message : Message Label Value} {event : ProcEvent}
    (blocked : BlockedHead network channel message) (move : ProcStep event network next) :
    BlockedHead next channel message := by
  have ⟨⟨_, queued⟩, waiting, cannot⟩ := blocked
  have inactive : channel.receiver ≠ event.subject := by
    intro subject
    have ownMove := move.1
    rw [← subject] at ownMove
    obtain ⟨receive, peer⟩ := waiting.step_direction_peer ownMove
    obtain ⟨direction, actualChannel, payload⟩ := event
    change direction = .receive at receive
    subst direction
    have sender : actualChannel.sender = channel.sender := peer
    have receiver : channel.receiver = actualChannel.receiver := subject
    have same : actualChannel = channel := by
      cases actualChannel
      cases channel
      cases sender
      cases receiver
      rfl
    subst actualChannel
    exact blocked.no_receive move
  refine ⟨move.2.2.retain_head queued ?_, ?_⟩
  · intro direction same
    apply inactive
    simp [Cfsm.Event.subject, direction, same]
  · rw [move.2.1 _ inactive]
    exact ⟨waiting, cannot⟩

private theorem BlockedHead.after_run {network next : Network} {channel : Cfsm.Channel n}
    {message : Message Label Value} {trace : List ProcEvent}
    (blocked : BlockedHead network channel message) (run : Run ProcStep trace network next) :
    BlockedHead next channel message := by
  induction run with
  | empty => exact blocked
  | cons moved _ ih => exact ih (blocked.after_step moved)

/-- A role with a local receive at a valid type waits for a distinct peer. -/
private theorem WaitsFor.distinct {role peer : Fin n} {program : Proc (Fin n) Label Value 0}
    {type : Scoped.Async.Endpoint n Label SortName} (waiting : WaitsFor program peer)
    (typed : Typed program type) (valid : Scoped.Global.peersDistinct role type) : role ≠ peer := by
  obtain ⟨_, _, _, input⟩ := waiting.type_ready typed
  exact (Scoped.Global.peersDistinct_step valid input).1

private theorem deadlock_has_no_step {network : Network}
    (blocked : ∀ role, Terminates (network.programs role) ∨ ∃ peer, WaitsFor (network.programs role) peer)
    (empty : ∀ channel : Cfsm.Channel n,
      WaitsFor (network.programs channel.receiver) channel.sender → network.queues channel = []) :
    ∀ event next, ¬ ProcStep event network next := by
  intro event next move
  rcases blocked event.subject with done | ⟨peer, waiting⟩
  · have notStopped := done.step_iff.mp move.1
    obtain ⟨direction, channel, message⟩ := event
    cases direction <;> cases notStopped
  · obtain ⟨receive, sender⟩ := waiting.step_direction_peer move.1
    have receiver : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, receive]
    have fromSender : event.channel.sender = peer := by
      simpa only [Event.erase, Scoped.Async.peer, receive] using sender
    have awaiting : WaitsFor (network.programs event.channel.receiver) event.channel.sender := by
      simpa only [← receiver, fromSender] using waiting
    have queue := move.2.2.1
    have noMessage := empty event.channel awaiting
    simp only [receive, noMessage] at queue
    cases queue

private theorem action_at {run : Cfsm.Execution ProcStep} {i : Nat} {event : ProcEvent}
    (emitted : run.events i = some event) : ProcStep event (run.states i) (run.states (i + 1)) := by
  have follows := run.follows i
  simpa only [Cfsm.ExecutionStep, emitted] using follows

theorem ProcessLive.noError {network : Network}
    (live : ProcessLive network)
    (distinct : ∀ role peer, WaitsFor (network.programs role) peer → role ≠ peer) :
    ¬ Error network := by
  intro err
  obtain ⟨run, starts, fair⟩ := network.exists_fair
  have progresses := live run starts fair
  cases err with
  | mismatch channel message rest queued waiting cannot =>
    obtain ⟨i, _, emitted⟩ := progresses.1 0 channel message rest (starts.symm ▸ queued)
    obtain ⟨_, ran⟩ := run.runsTo i
    rw [starts] at ran
    have blocked : BlockedHead network channel message := ⟨⟨rest, queued⟩, waiting, cannot⟩
    exact (blocked.after_run ran).no_receive (action_at emitted)
  | orphan channel nonempty cannot =>
    cases queue : network.queues channel with
    | nil => exact nonempty queue
    | cons message rest =>
      obtain ⟨i, _, emitted⟩ := progresses.1 0 channel message rest (starts.symm ▸ queue)
      obtain ⟨_, ran⟩ := run.runsTo i
      rw [starts] at ran
      exact cannot ((MayAct.of_network_step (action_at emitted)).before_run ran)
  | starvation channel waiting empty cannot =>
    obtain ⟨i, _, message, emitted⟩ := progresses.2 0 channel (starts.symm ▸ waiting)
    obtain ⟨_, ran⟩ := run.runsTo i
    rw [starts] at ran
    have queue : (run.states i).queues channel = message :: (run.states (i + 1)).queues channel :=
      (action_at emitted).2.2.1
    rw [remains_empty_of_no_send ran empty cannot] at queue
    cases queue
  | deadlock blocked pending empty =>
    obtain ⟨role, peer, waiting⟩ := pending
    let channel : Cfsm.Channel n := ⟨peer, role, Ne.symm (distinct role peer waiting)⟩
    have enabled := Cfsm.Live.hasStep_of_waiting live (channel := channel) waiting
    obtain ⟨event, next, move⟩ := enabled
    exact deadlock_has_no_step blocked empty event next move

private theorem distinct_peers_after_run {before after : Types} {trace : List (Scoped.Async.FifoEvent n Label SortName)}
    (run : Run Scoped.Async.Configuration.step trace before after)
    (valid : ∀ role, Scoped.Global.peersDistinct role (before.endpoints role)) :
    ∀ role, Scoped.Global.peersDistinct role (after.endpoints role) := by
  induction run with
  | empty => exact valid
  | @cons event source middle finish rest move _ ih =>
    apply ih
    intro role
    by_cases active : role = event.subject
    · subst role
      exact (Scoped.Global.peersDistinct_step (valid event.subject) move.1).2
    · rw [move.2.1 role active]
      exact valid role

/-- Fair process liveness rules out all reachable communication errors
when the network implements endpoints with distinct peers. -/
theorem ProcessLive.noReachableError {network : Network} {types : Types} (live : ProcessLive network)
    (typed : network.Implements types)
    (valid : ∀ role, Scoped.Global.peersDistinct role (types.endpoints role)) :
    ¬ CanReachError network := by
  rintro ⟨trace, after, run, err⟩
  obtain ⟨typeAfter, progressed, preserved⟩ := Configuration.run_preservation run typed
  have peers := distinct_peers_after_run progressed valid
  have residualLive : ProcessLive after := Cfsm.Live.after_run Configuration.persistent live run
  apply residualLive.noError _ err
  intro role peer waiting
  exact waiting.distinct (preserved.1 role) (peers role)

/-- Queue typing in a live environment rules out all reachable process
communication errors for endpoints that do not address themselves. -/
theorem TypeLive.noReachableError {network : Network} {types : Types} (live : TypeLive types)
    (typed : network.Implements types)
    (valid : ∀ role, Scoped.Global.peersDistinct role (types.endpoints role)) :
    ¬ CanReachError network :=
  (live.processLive typed).noReachableError typed valid

/-- At a live state, a receiver already waiting on a channel accepts its
queued head. The role cannot change its menu before its first receive,
and that receive must consume the current queue head. -/
theorem TypeLive.receive_compatible {types : Types} (live : TypeLive types)
    {channel : Cfsm.Channel n} {label : Label} {sorts : List SortName}
    {rest : List (Label × List SortName)}
    (queued : types.queues channel = (label, sorts) :: rest) (waiting : TypeWaitsFor types channel) :
    ∃ after, Scoped.Local.Step .receive channel.sender label sorts (types.endpoints channel.receiver) after := by
  obtain ⟨run, begins, fair⟩ := Scoped.Async.Configuration.exists_fair types
  have progress := live run begins fair
  obtain ⟨later, _, didReceive⟩ := progress.1 0 channel (label, sorts) rest (begins.symm ▸ queued)
  let test := fun (event : Scoped.Async.FifoEvent n Label SortName) => event.subject = channel.receiver
  cases first : run.nextSelected test 0 with
  | none =>
    exact ((Cfsm.Execution.nextSelected_none_iff run test 0).mp first
      later (Nat.zero_le _) ⟨.receive, channel, (label, sorts)⟩ didReceive rfl).elim
  | some picked =>
    obtain ⟨index, event⟩ := picked
    obtain ⟨_, actual, receiver, earliest⟩ := Cfsm.Execution.nextSelected_spec first
    obtain ⟨_, localStep, _⟩ := Scoped.Async.endpointPath_step (role := channel.receiver) first
    rw [begins] at localStep
    obtain ⟨otherLabel, otherSorts, next, waitingStep⟩ := waiting
    have nextAction : Scoped.Local.Step event.direction (Scoped.Async.peer event) event.message.1 event.message.2
        (types.endpoints channel.receiver) ((run.states (index + 1)).endpoints channel.receiver) := localStep
    obtain ⟨direction, otherPeer⟩ := nextAction.direction_peer waitingStep
    let expected : Scoped.Async.FifoEvent n Label SortName := ⟨.receive, channel, (label, sorts)⟩
    have keys := Cfsm.Event.key_of_subject_peer (second := expected) direction receiver otherPeer
    have onChannel : event.channel = channel := congrArg Prod.snd keys
    have received : run.events index = some ⟨.receive, channel, event.message⟩ := by
      obtain ⟨actualDir, actualChannel, payload⟩ := event
      change actualDir = .receive at direction
      change actualChannel = channel at onChannel
      subst actualDir
      subst actualChannel
      exact actual
    obtain ⟨before, _, ordered, consumed⟩ := run.first_receive_head
      Scoped.Async.Configuration.queues (fun moved => moved.2.2)
      (begins.symm ▸ queued) (Nat.zero_le index) received
    have atFirst : before = index := by
      apply Nat.le_antisymm ordered
      apply Classical.byContradiction
      intro unequal
      exact earliest before (Nat.zero_le _) (by omega) expected consumed rfl
    subst before
    have sent : event = expected := Option.some.inj (actual.symm.trans consumed)
    subst event
    exact ⟨_, localStep⟩

/-- Replace one endpoint, keeping every other endpoint and FIFO buffer. -/
def replaceEndpoint (types : Types) (hole : Fin n) (replacement : Scoped.Async.Endpoint n Label SortName) :
    Types :=
  ⟨fun role => if role = hole then replacement else types.endpoints role, types.queues⟩

/-- The type-level liveness preservation property for one replacement.
Outgoing queues at the hole start empty, and other queues may contain messages. -/
def PreservesTypeLive [DecidableEq Label] (hole : Fin n)
    (candidate expected : Scoped.Async.Endpoint n Label SortName) : Prop :=
  ∀ types : Types, types.endpoints hole = expected → ValidEndpoints types.endpoints →
    (∀ channel, channel.sender = hole → types.queues channel = []) →
    TypeLive types → TypeLive (replaceEndpoint types hole candidate)

private theorem replacement_implements
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {endpoints : Scoped.Async.Endpoints n Label SortName} {candidate : Scoped.Async.Endpoint n Label SortName}
    {program : Proc (Fin n) Label Value 0}
    (typed : Typed program candidate)
    (peers : ∀ role (other : role ≠ context.hole), Typed (context.peers role other) (endpoints role)) :
    (⟨context.plug program, queues⟩ : Network).Implements
      (replaceEndpoint ⟨endpoints, fun channel => (queues channel).map Message.erase⟩ context.hole candidate) := by
  refine ⟨?_, fun _ => rfl⟩
  intro role
  by_cases same : role = context.hole
  · subst role
    simpa [Sync.Context.plug, replaceEndpoint] using typed
  · simpa [Sync.Context.plug, replaceEndpoint, same] using peers role same

/-- Type-level preservation entails fair liveness for every concrete
implementation of the candidate in the same context. -/
theorem liveReplacementAt_of_preserves_typeLive [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (preserves : PreservesTypeLive context.hole candidate expected) :
    LiveReplacementAt context queues candidate expected := by
  rintro ⟨empty, endpoints, atHole, valid, live, peers⟩ program typed
  have replacedLive := preserves _ atHole valid (fun channel sender => by simp [empty channel sender]) live
  exact replacedLive.processLive (replacement_implements typed peers)

/-- A finite communication error refutes fair-liveness replacement for a
candidate whose endpoint communicates only with other participants. -/
theorem LiveReplacementAt.safeReplacementAt [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (live : LiveReplacementAt context queues candidate expected)
    (distinct : Scoped.Global.peersDistinct context.hole candidate) :
    SafeReplacementAt context queues candidate expected := by
  intro accepts program typed
  have processLive := live accepts program typed
  obtain ⟨_, endpoints, _, valid, _, peers⟩ := accepts
  apply processLive.noReachableError (replacement_implements typed peers)
  intro role
  by_cases same : role = context.hole
  · subst role
    simpa [replaceEndpoint] using distinct
  · simpa [replaceEndpoint, same] using (valid role).2.2

/-- Type-level preservation entails operational safety for every concrete
implementation of the candidate in the same context. -/
theorem safeReplacementAt_of_preserves_typeLive [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (distinct : Scoped.Global.peersDistinct context.hole candidate)
    (preserves : PreservesTypeLive context.hole candidate expected) :
    SafeReplacementAt context queues candidate expected :=
  (liveReplacementAt_of_preserves_typeLive preserves).safeReplacementAt distinct

/-- Asynchronous subtyping preserves liveness for a replacement at the
given hole. The typed result also permits pre-existing outgoing messages. -/
theorem preservesTypeLive_of_async_subtype [DecidableEq Label] {hole : Fin n}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (subtype : Scoped.Local.Async.AsyncSubtype candidate expected)
    (guarded : candidate.guarded) (distinct : candidate.distinctLabels) :
    PreservesTypeLive hole candidate expected := by
  intro types atHole valid _ live
  have replaces : (replaceEndpoint types hole candidate).endpoints hole = candidate := by
    simp [replaceEndpoint]
  apply Scoped.Async.Configuration.live_of_async_subtype (hole := hole)
    (candidate := replaceEndpoint types hole candidate) (expected := types)
    ?_ (replaces.symm ▸ guarded) (replaces.symm ▸ distinct) valid ?_ rfl live
  · simpa only [replaces, atHole] using subtype
  · intro role outside
    simp [replaceEndpoint, outside]

/-- Every well-typed implementation of a guarded asynchronous subtype with
distinct labels preserves fair liveness in an accepting process context. -/
theorem liveReplacementAt_of_async_subtype [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (subtype : Scoped.Local.Async.AsyncSubtype candidate expected) (guarded : candidate.guarded)
    (distinct : candidate.distinctLabels) :
    LiveReplacementAt context queues candidate expected :=
  liveReplacementAt_of_preserves_typeLive (preservesTypeLive_of_async_subtype subtype guarded distinct)

/-- A send-only candidate preserves fair FIFO liveness if every path its
well-typed programs can execute refines a path of each expected input
pruning. A typed program can resolve fewer output paths than the type. -/
theorem liveReplacementAt_of_send_paths [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Scoped.Global.peersDistinct context.hole candidate)
    (sends : candidate.AllGuards (fun guard => guard.1 = .send))
    (findMatch : ∀ {program : Proc (Fin n) Label Value 0} {path : Scoped.Local.Async.Path
        (Scoped.Local.Async.Action (Fin n) Label SortName)},
      Typed program candidate → ExecutesPath program path →
      ∀ tree, Scoped.Local.Async.Prunes .receive Scoped.Local.observes expected tree →
        ∃ reference, Scoped.Local.Async.Follows Scoped.Local.Async.Tree.observes tree reference ∧
          Scoped.Local.Async.Refines path reference) :
    LiveReplacementAt context queues candidate expected := by
  rintro ⟨_, endpoints, atHole, valid, live, peers⟩ program typed run starts fair
  let reference : Types := ⟨endpoints, fun channel => (queues channel).map Message.erase⟩
  let types := replaceEndpoint reference context.hole candidate
  have implementsInitial : (run.states 0).Implements types :=
    starts.symm ▸ replacement_implements typed peers
  obtain ⟨erased, begins, events, implements⟩ := Configuration.execution_preservation run implementsInitial
  have erasedFair := Configuration.erased_fair fair events implements
  have candidateAtHole : (erased.states 0).endpoints context.hole = candidate := by
    simp [begins, types, replaceEndpoint]
  have guarded := candidateAtHole.symm ▸ candidateValid.1
  have distinct := candidateAtHole.symm ▸ candidateValid.2.1
  have unique := Scoped.Local.Unambiguous.of_validated guarded distinct
  have maximal := Scoped.Async.endpointPath_maximal_of_sends erasedFair guarded distinct
    (candidateAtHole.symm ▸ candidateValid.2.2) (candidateAtHole.symm ▸ sends)
  have runs := Configuration.erased_endpoint_executesPath events implements context.hole unique maximal 0
  have startsProgram : (run.states 0).programs context.hole = program := by simp [starts, Sync.Context.plug]
  refine process_execution_live_of_erased
    (Scoped.Async.Configuration.execution_live_of_endpoint_path_refinement
      (expected := reference) erasedFair valid unique ?_ ?_ live maximal ?_) events implements
  · intro role outside
    simp [begins, types, replaceEndpoint, outside]
  · rw [begins]
    rfl
  · intro tree selected
    exact findMatch typed (startsProgram ▸ runs) tree (atHole ▸ selected)

/-- A guarded asynchronous subtype with distinct labels and peers can
replace the expected endpoint in any accepting process context. -/
theorem safeReplacementAt_of_async_subtype [DecidableEq Label]
    {context : Sync.Context n Label Value} {queues : Cfsm.Queues n (Message Label Value)}
    {candidate expected : Scoped.Async.Endpoint n Label SortName}
    (subtype : Scoped.Local.Async.AsyncSubtype candidate expected) (guarded : candidate.guarded)
    (distinct : candidate.distinctLabels) (separate : Scoped.Global.peersDistinct context.hole candidate) :
    SafeReplacementAt context queues candidate expected :=
  safeReplacementAt_of_preserves_typeLive separate (preservesTypeLive_of_async_subtype subtype guarded distinct)

end Mpst.Process.Async
