import Mpst.Scoped.Characteristic.Replay.Prefix
import Mpst.Scoped.Async.Execution.Liveness

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

/-- A receive from the reference execution is already enabled once its
receiver has the same local history and its sender has reached at least
the sending prefix of the reference. Additional sends only append to the
queue. -/
theorem enabled_receive_of_causal_prefix {run reference : Exec}
    {channel : Cfsm.Channel n} {message : Label × List SortName} {time tested : Nat}
    (initial : run.states 0 = reference.states 0)
    (unique : Local.Unambiguous ((run.states 0).endpoints channel.receiver))
    (receives : endpointTrace channel.receiver (run.traceBefore time) =
      endpointTrace channel.receiver (reference.traceBefore tested))
    (sends : endpointTrace channel.sender (reference.traceBefore tested) <+:
      endpointTrace channel.sender (run.traceBefore time))
    (fired : reference.events tested = some ⟨.receive, channel, message⟩) :
    ∃ after, Configuration.step ⟨.receive, channel, message⟩ (run.states time) after := by
  have original := Cfsm.Execution.event_step fired
  have sameEndpoint := endpoint_eq_of_same_trace
    (congrArg (fun state => state.endpoints channel.receiver) initial) unique receives
  have sameReceives : Cfsm.channelMessages .receive channel (run.traceBefore time) =
      Cfsm.channelMessages .receive channel (reference.traceBefore tested) := by
    rw [← endpointMessages_endpointTrace .receive, ← endpointMessages_endpointTrace .receive]
    exact congrArg (endpointMessages .receive channel.sender) receives
  obtain ⟨more, furtherSends⟩ : Cfsm.channelMessages .send channel (reference.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (run.traceBefore time) := by
    rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
    exact sends.filterMap _
  have originalHead : (reference.states tested).queues channel =
      message :: (reference.states (tested + 1)).queues channel := original.2.2.1
  have atRun := Configuration.queue_balance (run.traceBefore_runs time) channel
  have atReference := Configuration.queue_balance (reference.traceBefore_runs tested) channel
  rw [initial, sameReceives, ← furtherSends, ← List.append_assoc, atReference, List.append_assoc,
    originalHead] at atRun
  have head := List.append_cancel_left atRun
  apply Configuration.enabled_of_endpoint_step (next := (reference.states (tested + 1)).endpoints channel.receiver)
  · exact sameEndpoint.symm ▸ original.1
  · intro _
    exact ⟨_, head.symm⟩

end Mpst.Scoped.Async

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
private abbrev Waits (state : Async.Configuration n Label SortName) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

/-- An enabled action at the replacement endpoint of a round boundary. -/
def CharacteristicPrefix.HoleEnabled {hole : Fin n} {tester : L} {run : Exec}
    (prior : CharacteristicPrefix hole tester run) : Prop :=
  ∃ event : Fifo, ∃ after, event.subject = hole ∧
    Async.Configuration.step event (prior.ordered.states prior.cut) after

def CharacteristicPrefix.holeTrace {hole : Fin n} {tester : L} {run : Exec}
    (prior : CharacteristicPrefix hole tester run) :=
  Async.endpointTrace hole (prior.ordered.traceBefore prior.cut)

private theorem CharacteristicPrefix.prioritizeHole {hole : Fin n} {tester : L} {run : Exec}
    (prior : CharacteristicPrefix hole tester run)
    (unique : Local.Unambiguous ((run.states 0).endpoints hole)) :
    ∃ next : CharacteristicPrefix hole tester run,
      prior.cut ≤ next.cut ∧ next.ordered.traceBefore prior.cut = prior.ordered.traceBefore prior.cut ∧
      next.tested = prior.tested ∧ next.residual = prior.residual ∧
      (prior.HoleEnabled → prior.holeTrace.length < next.holeTrace.length) := by
  classical
  by_cases available : prior.HoleEnabled
  · obtain ⟨request, _, wanted, enabled⟩ := available
    have tailUnique : Local.Unambiguous ((prior.ordered.states prior.cut).endpoints hole) :=
      Async.Configuration.unambiguous_after_run (prior.ordered.traceBefore_runs prior.cut)
        hole (prior.starts.symm ▸ unique)
    obtain ⟨tail, event, starts, fired, serves, fairTail, replays⟩ :=
      Async.fair_start_with_service (run := prior.ordered.suffix prior.cut) (prior.fair.suffix prior.cut)
        enabled (fun subject => (show Local.Unambiguous
          ((prior.ordered.states prior.cut).endpoints _) from (subject.trans wanted).symm ▸ tailUnique).step_unique)
    have does : event.subject = hole := by
      have same : event.subject = request.subject := by simp [Cfsm.Event.subject, serves.1, serves.2.1]
      exact same.trans wanted
    have step : Async.Configuration.step event (prior.ordered.states prior.cut) (tail.states 1) :=
      starts ▸ Cfsm.Execution.event_step fired
    obtain ⟨ordered, begins, fair, keeps, suffix, schedule⟩ :=
      Async.reschedule_suffix replays starts fairTail prior.slots
    have one : tail.traceBefore 1 = [event] := by rw [Cfsm.Execution.traceBefore_succ, fired]; rfl
    have atEnd : ordered.states (prior.cut + 1) = tail.states 1 :=
      congrArg (fun e : Exec => e.states 1) suffix
    have longer : ordered.traceBefore (prior.cut + 1) = prior.ordered.traceBefore prior.cut ++ [event] := by
      rw [Cfsm.Execution.traceBefore_add, keeps, suffix, one]
    have newSlots : (ordered.traceBefore (prior.cut + 1)).length = prior.cut + 1 := by
      rw [longer, List.length_append, prior.slots]
      rfl
    have noContact : Async.peer event ≠ hole := by
      intro peer
      cases kind : event.direction
      · exact event.channel.distinct
          ((show event.channel.sender = hole by simpa [Cfsm.Event.subject, kind] using does).trans
            (show event.channel.receiver = hole by simpa [Async.peer, kind] using peer).symm)
      · exact event.channel.distinct
          ((show event.channel.sender = hole by simpa [Async.peer, kind] using peer).trans
            (show event.channel.receiver = hole by simpa [Cfsm.Event.subject, kind] using does).symm)
    have newContacts : contactTrace hole (ordered.traceBefore (prior.cut + 1)) = prior.tested := by
      rw [longer]
      simpa [contactTrace, noContact] using prior.contacts
    have projected : CharacteristicPeers hole prior.residual (ordered.states (prior.cut + 1)).endpoints := by
      intro role outside
      rw [atEnd, step.2.1 role (does.symm ▸ outside)]
      exact prior.projected role outside
    have empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
        (ordered.states (prior.cut + 1)).queues channel = [] := by
      intro channel sender receiver
      have other : channel ≠ event.channel := by
        rintro rfl
        cases kind : event.direction
        · exact sender (by simpa [Cfsm.Event.subject, kind] using does)
        · exact receiver (by simpa [Cfsm.Event.subject, kind] using does)
      rw [atEnd, step.2.2.2 channel other]
      exact prior.empty channel sender receiver
    have newPeerTraces role (outside : role ≠ hole) :
        Async.endpointTrace role (ordered.traceBefore (prior.cut + 1)) =
          (traceAt role (linearRounds hole prior.tested)).map LocalAction.toAsyncAction := by
      have idle : Async.endpointTrace role [event] = [] := by
        have other : event.subject ≠ role := does ▸ Ne.symm outside
        simp [Async.endpointTrace, other]
      rw [longer, Async.endpointTrace_append, idle, List.append_nil, prior.peerTraces role outside]
    let next : CharacteristicPrefix hole tester run :=
      ⟨ordered, prior.cut + 1, prior.tested, prior.residual, begins.trans prior.starts, fair,
        schedule.trans prior.reschedules, newSlots, newContacts, newPeerTraces, prior.path, prior.distinct, projected, empty⟩
    refine ⟨next, Nat.le_succ _, keeps, rfl, rfl, fun _ => ?_⟩
    change prior.holeTrace.length < (Async.endpointTrace hole (ordered.traceBefore (prior.cut + 1))).length
    rw [longer, Async.endpointTrace_append, List.length_append]
    simp [CharacteristicPrefix.holeTrace, Async.endpointTrace, does]
  · exact ⟨prior, Nat.le_refl _, rfl, rfl, rfl, fun impossible => (available impossible).elim⟩

theorem CharacteristicPrefix.Extends.trace_prefix {hole : Fin n} {tester : L} {run : Exec}
    {prior next : CharacteristicPrefix hole tester run} {action : LocalAction (Fin n) Label SortName}
    (extension : prior.Extends next action) :
    prior.ordered.traceBefore prior.cut <+: next.ordered.traceBefore next.cut :=
  extension.keeps ▸ next.ordered.traceBefore_prefix (Nat.le_of_lt extension.grows)

/-- At every nonterminal boundary, execute an enabled hole action before
starting the next tester round. All earlier rounds are preserved. -/
theorem exists_characteristic_contact_prefixes_prioritizing_hole [DecidableEq Label]
    {hole : Fin n} {tester : L} {run : Exec}
    (guarded : tester.guarded) (labels : tester.distinctLabels) (distinct : peersDistinct hole tester)
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues Waits) :
    ∃ prefixes : Nat → CharacteristicPrefix hole tester run,
      (prefixes 0).ordered = run ∧ (prefixes 0).cut = 0 ∧
      (prefixes 0).tested = [] ∧ (prefixes 0).residual = tester ∧
      ∀ i, (Local.observes (prefixes i).residual .end ∧ prefixes (i + 1) = prefixes i) ∨
        ∃ action, (prefixes i).Extends (prefixes (i + 1)) action ∧
          ((prefixes i).HoleEnabled → (prefixes i).holeTrace.length < (prefixes (i + 1)).holeTrace.length) := by
  apply exists_characteristic_contact_prefixes_with guarded labels distinct projected empty fair
    (preserved := fun prior next => prior.HoleEnabled → prior.holeTrace.length < next.holeTrace.length)
  intro prior direction peer first rest observed
  obtain ⟨ready, before, keeps, sameTested, sameResidual, prioritizes⟩ := prior.prioritizeHole (unique hole)
  obtain ⟨next, label, sorts, extension⟩ :=
    ready.extend (sameResidual.symm ▸ observed) (fun role _ => unique role) live
  have keptSlots : (next.ordered.traceBefore ready.cut).length = ready.cut := by
    rw [extension.keeps, ready.slots]
  have allOld : next.ordered.traceBefore prior.cut = prior.ordered.traceBefore prior.cut := by
    rw [← Cfsm.Execution.traceBefore_take next.ordered before keptSlots, extension.keeps,
      Cfsm.Execution.traceBefore_take ready.ordered before ready.slots, keeps]
  have toReady : prior.ordered.traceBefore prior.cut <+: ready.ordered.traceBefore ready.cut :=
    keeps ▸ ready.ordered.traceBefore_prefix before
  refine ⟨next, label, sorts, ⟨Nat.lt_of_le_of_lt before extension.grows, allOld,
    sameTested ▸ extension.adds, sameResidual ▸ extension.step, ?_⟩, ?_⟩
  · intro role outside
    exact Nat.lt_of_le_of_lt (toReady.filterMap _).length_le (extension.peersAdvance role outside)
  · intro enabled
    exact Nat.lt_of_lt_of_le (prioritizes enabled) (extension.trace_prefix.filterMap _).length_le

/-- Prioritizing enabled hole actions ensures that infinite tester rounds
cover every finite prefix of the original hole trace, including any
receive-only suffix. -/
theorem CharacteristicPrefix.hole_trace_cofinal {hole : Fin n} {tester : L} {run : Exec}
    (prefixes : Nat → CharacteristicPrefix hole tester run)
    (progress : ∀ i, ∃ action, (prefixes i).Extends (prefixes (i + 1)) action ∧
      ((prefixes i).HoleEnabled → (prefixes i).holeTrace.length < (prefixes (i + 1)).holeTrace.length))
    (unique : Local.Unambiguous ((run.states 0).endpoints hole))
    (live : run.Live Async.Configuration.queues Waits) (time : Nat) :
    ∃ i, Async.endpointTrace hole (run.traceBefore time) <+: (prefixes i).holeTrace := by
  classical
  have extendsRounds i : ∃ action, (prefixes i).Extends (prefixes (i + 1)) action := by
    obtain ⟨action, extension, _⟩ := progress i
    exact ⟨action, extension⟩
  have grows {i j : Nat} (order : i ≤ j) :
      (prefixes i).ordered.traceBefore (prefixes i).cut <+:
        (prefixes j).ordered.traceBefore (prefixes j).cut := by
    induction order with
    | refl => exact List.prefix_rfl
    | @step j _ ih =>
      obtain ⟨_, extension⟩ := extendsRounds j
      exact ih.trans extension.trace_prefix
  induction time with
  | zero => exact ⟨0, List.nil_prefix⟩
  | succ time ih =>
    obtain ⟨i, covers⟩ := ih
    cases fired : run.events time with
    | none =>
      exact ⟨i, by simpa [Cfsm.Execution.traceBefore_succ, fired] using covers⟩
    | some event =>
      by_cases active : event.subject = hole
      · obtain ⟨direction, channel, message⟩ := event
        cases direction with
        | send => exact CharacteristicPrefix.hole_send_covered prefixes extendsRounds live active fired
        | receive =>
          have receiver : channel.receiver = hole := active
          have outside : channel.sender ≠ hole := receiver ▸ channel.distinct
          let j := max i time
          let reached := prefixes j
          have throughHistory : Async.endpointTrace hole (run.traceBefore time) <+: reached.holeTrace :=
            covers.trans ((grows (Nat.le_max_left i time)).filterMap _)
          have countNew : (Async.endpointTrace hole (run.traceBefore (time + 1))).length =
              (Async.endpointTrace hole (run.traceBefore time)).length + 1 := by
            rw [Cfsm.Execution.traceBefore_succ, fired, Async.endpointTrace_append, List.length_append]
            simp [Async.endpointTrace, Cfsm.Event.subject, receiver]
          by_cases longEnough : (Async.endpointTrace hole (run.traceBefore (time + 1))).length ≤ reached.holeTrace.length
          · exact ⟨j, reached.reschedules.symm.role_prefix hole longEnough⟩
          · have sameHistory := throughHistory.eq_of_length_le (by omega : reached.holeTrace.length ≤
                (Async.endpointTrace hole (run.traceBefore time)).length)
            have peerHistory := (CharacteristicPrefix.peer_trace_cofinal prefixes extendsRounds time
              channel.sender outside).trans ((grows (Nat.le_max_right i time)).filterMap _)
            have receiverValid : Local.Unambiguous ((reached.ordered.states 0).endpoints channel.receiver) := by
              rw [receiver, reached.starts]
              exact unique
            obtain ⟨after, enabled⟩ := Async.enabled_receive_of_causal_prefix
              (time := reached.cut) reached.starts receiverValid (by simpa [receiver, CharacteristicPrefix.holeTrace]
                using sameHistory.symm) peerHistory fired
            obtain ⟨_, _, priority⟩ := progress j
            have now := priority ⟨_, after, active, enabled⟩
            change reached.holeTrace.length < (prefixes (j + 1)).holeTrace.length at now
            have prior := throughHistory.length_le
            exact ⟨j + 1, (prefixes (j + 1)).reschedules.symm.role_prefix hole (by
              change _ ≤ (prefixes (j + 1)).holeTrace.length
              omega)⟩
      · exact ⟨i, by
          simpa [Cfsm.Execution.traceBefore_succ, fired, Async.endpointTrace_append, Async.endpointTrace, active]
            using covers⟩

end Mpst.Scoped.Global
