import Mpst.Theory.Fifo.QueueReplay
import Mpst.Theory.Fifo.Product
import Mpst.Scoped.Async.Subtyping.Refinement
import Mpst.Scoped.Syntax.LocalPeers

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName Control : Type}
variable {transition : EndpointTransition n Label SortName Control}
local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
abbrev EndpointTransition.onAction (step : EndpointTransition n Label SortName Control) (action : Act) :
    Control → Control → Prop :=
  step action.direction action.peer action.label action.sorts

local notation "LocalMove" => EndpointTransition.onAction transition

/-- The owner is distinct from the peer of every reachable action. -/
def EndpointTransition.PeersDistinct (transition : EndpointTransition n Label SortName Control)
    (owner : Fin n) (initial : Control) : Prop :=
  ∀ {trace current next direction other label sorts},
    Run transition.onAction trace initial current → transition direction other label sorts current next → owner ≠ other

theorem _root_.Mpst.Scoped.Global.peersDistinct_transition {role : Fin n} {source : Endpoint n Label SortName}
    (separate : Global.peersDistinct role source) :
    EndpointTransition.PeersDistinct (Local.Step (depth := 0)) role source := by
  intro _ _ _ _ _ _ _ trace action
  induction trace with
  | empty => exact (Global.peersDistinct_step separate action).1
  | cons moved _ ih => exact ih (Global.peersDistinct_step separate moved).2 action

/-- The local action performed by the subject of a FIFO event. -/
def endpointAction (event : Fifo) : Act :=
  ⟨event.direction, peer event, event.message.1, event.message.2⟩

/-- Restrict a FIFO trace to the actions of one participant. -/
def endpointTrace (role : Fin n) (trace : List Fifo) : List Act :=
  trace.filterMap fun event => if event.subject = role then some (endpointAction event) else none

theorem endpointTrace_filter_of_constant (trace : List Fifo) (role : Fin n) (keep : Fifo → Bool) (value : Bool)
    (constant : ∀ event, event.subject = role → keep event = value) :
    endpointTrace role (trace.filter keep) = if value then endpointTrace role trace else [] := by
  induction trace with
  | nil => cases value <;> rfl
  | cons event rest ih =>
    by_cases active : event.subject = role
    · have selected := constant event active
      cases value with
      | false =>
        simpa only [endpointTrace, List.filter_cons, selected, Bool.false_eq_true, ite_false] using ih
      | true =>
        simp only [endpointTrace, List.filter_cons, selected, List.filterMap_cons, active, ite_true] at ih ⊢
        exact congrArg (_ :: ·) ih
    · cases retained : keep event <;>
        simpa only [endpointTrace, List.filter_cons, retained, Bool.false_eq_true,
          ite_false, ite_true, List.filterMap_cons, ite_eq_right active] using ih

/-- The endpoint trace is a valid local run for that participant. -/
theorem Configuration.endpoint_run_with {before after : Product}
    {trace : List Fifo} (run : Run (Configuration.stepWith transition) trace before after) (role : Fin n) :
    Run LocalMove
      (endpointTrace role trace) (before.endpoints role) (after.endpoints role) := by
  induction run with
  | empty => exact .empty
  | @cons event first middle last remaining move _ ih =>
    by_cases active : event.subject = role
    · subst role
      have original := Run.cons (event := endpointAction event)
        (step := LocalMove) move.1 ih
      simpa [endpointTrace] using original
    · have idle := move.2.1 role (Ne.symm active)
      simpa [endpointTrace, active, idle] using ih

/-- The endpoint trace is a valid local run for that participant. -/
theorem Configuration.endpoint_run {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (role : Fin n) :
    Run (fun (action : Act) =>
      Local.Step action.direction action.peer action.label action.sorts)
      (endpointTrace role trace) (before.endpoints role) (after.endpoints role) :=
  Configuration.endpoint_run_with run role

/-- A run preserves label determinacy of any endpoint that had it initially. -/
theorem Configuration.unambiguous_after_run {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (role : Fin n)
    (unique : Local.Unambiguous (before.endpoints role)) : Local.Unambiguous (after.endpoints role) := by
  suffices preserves : ∀ {source target : Endpoint n Label SortName} {performed : List Act},
      Run (fun action => Local.Step action.direction action.peer action.label action.sorts) performed source target →
      Local.Unambiguous source → Local.Unambiguous target from
    preserves (Configuration.endpoint_run run role) unique
  intro source target performed localRun determinacy
  induction localRun with
  | empty => exact determinacy
  | cons step _ ih => exact ih (determinacy.step step)

/-- A local guard invariant restricts every recorded action of that endpoint. -/
theorem Configuration.endpointTrace_allGuards {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (role : Fin n)
    {allowed : Direction × Fin n → Prop} (guards : (before.endpoints role).AllGuards allowed) :
    ∀ action ∈ endpointTrace role trace, allowed (action.direction, action.peer) := by
  suffices respects : ∀ {source target : Endpoint n Label SortName} {performed : List Act},
      Run (fun action => Local.Step action.direction action.peer action.label action.sorts) performed source target →
      source.AllGuards allowed → ∀ action ∈ performed, allowed (action.direction, action.peer) from
    respects (Configuration.endpoint_run run role) guards
  intro source target performed localRun validSource
  induction localRun with
  | empty => exact fun _ absent => (List.not_mem_nil absent).elim
  | cons step _ ih =>
    obtain ⟨valid, preserved⟩ := step.allGuards validSource
    intro action member
    rcases List.mem_cons.mp member with rfl | later
    · exact valid
    · exact ih preserved action later

/-- Erasing endpoint control leaves the queue transitions of the same run. -/
theorem Configuration.queue_run_with {before after : Product}
    {trace : List Fifo} (run : Run (Configuration.stepWith transition) trace before after) :
    Run Cfsm.QueueStep trace before.queues after.queues := by
  induction run with
  | empty => exact .empty
  | cons move _ ih => exact .cons move.2.2 ih

/-- Erasing endpoint control leaves the queue transitions of the same run. -/
theorem Configuration.queue_run {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) :
    Run Cfsm.QueueStep trace before.queues after.queues :=
  Configuration.queue_run_with run

/-- An interleaving is feasible when each role can perform its part and the
same interleaving respects the FIFO queues. -/
theorem Configuration.run_of_endpoint_runs_with {before after : Product} {trace : List Fifo}
    (queues : Run Cfsm.QueueStep trace before.queues after.queues)
    (endpoints : ∀ role, Run LocalMove
      (endpointTrace role trace) (before.endpoints role) (after.endpoints role)) :
    Run (Configuration.stepWith transition) trace before after := by
  obtain ⟨source, beforeQueues⟩ := before
  obtain ⟨target, afterQueues⟩ := after
  change Run Cfsm.QueueStep trace beforeQueues afterQueues at queues
  induction queues generalizing source target with
  | empty =>
    have same : source = target := by
      funext role
      have path := endpoints role
      change Run _ [] (source role) (target role) at path
      generalize target role = final at path ⊢
      cases path
      rfl
    subst target
    exact .empty
  | @cons event first middle last rest queue _ ih =>
    have performed := endpoints event.subject
    simp only [endpointTrace, List.filterMap_cons, ite_true] at performed
    cases performed with
    | @cons _ _ next _ _ action remaining =>
      let controls (role : Fin n) := if role = event.subject then next else source role
      let state : Product := ⟨controls, middle⟩
      have moved : (Configuration.stepWith transition) event ⟨source, first⟩ state := by
        refine ⟨?_, fun role idle => by simp [state, controls, idle], queue⟩
        simpa [state, controls, endpointAction] using action
      refine .cons moved (ih (source := controls) (target := target) ?_)
      intro role
      by_cases active : role = event.subject
      · subst role
        simpa only [controls, ite_true, endpointTrace] using remaining
      · have idle := endpoints role
        simp only [endpointTrace, List.filterMap_cons, ite_eq_right (Ne.symm active)] at idle
        simpa [controls, active, endpointTrace] using idle

/-- An interleaving is feasible when each role can perform its part and the
same interleaving respects the FIFO queues. -/
theorem Configuration.run_of_endpoint_runs {before after : Configuration n Label SortName} {trace : List Fifo}
    (queues : Run Cfsm.QueueStep trace before.queues after.queues)
    (endpoints : ∀ role, Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
      (endpointTrace role trace) (before.endpoints role) (after.endpoints role)) :
    Run Configuration.step trace before after :=
  Configuration.run_of_endpoint_runs_with queues endpoints

/-- Moving an action ahead of events on other channels changes only its
subject's local trace. If a replacement has that local trace, the whole
reordered execution is feasible and retains the original final buffers. -/
theorem Configuration.move_earlier_with_local_run
    {before after replacement residual : Product}
    {segment suffix : List Fifo} {event : Fifo}
    (run : Run (Configuration.stepWith transition) (segment ++ event :: suffix) before after)
    (untouched : ∀ other ∈ segment, other.channel ≠ event.channel)
    (initialQueues : replacement.queues = before.queues) (finalQueues : residual.queues = after.queues)
    (otherEndpoints : ∀ role, role ≠ event.subject →
      replacement.endpoints role = before.endpoints role ∧ residual.endpoints role = after.endpoints role)
    (localRun : Run LocalMove
      (endpointTrace event.subject (event :: segment ++ suffix))
      (replacement.endpoints event.subject) (residual.endpoints event.subject)) :
    Run (Configuration.stepWith transition) (event :: segment ++ suffix) replacement residual := by
  apply Configuration.run_of_endpoint_runs_with
  · rw [initialQueues, finalQueues]
    exact Cfsm.QueueStep.move_earlier (Configuration.queue_run_with run) untouched
  · intro role
    by_cases active : role = event.subject
    · subst role
      exact localRun
    · obtain ⟨initial, final⟩ := otherEndpoints role active
      rw [initial, final]
      have old := Configuration.endpoint_run_with run role
      simpa only [List.cons_append, endpointTrace, List.filterMap_cons, List.filterMap_append,
        ite_eq_right (Ne.symm active)] using old

/-- Moving an action ahead of events on other channels changes only its
subject's local trace. If a replacement has that local trace, the whole
reordered execution is feasible and retains the original final buffers. -/
theorem Configuration.move_earlier_with_endpoint_run
    {before after replacement residual : Configuration n Label SortName}
    {segment suffix : List Fifo} {event : Fifo}
    (run : Run Configuration.step (segment ++ event :: suffix) before after)
    (untouched : ∀ other ∈ segment, other.channel ≠ event.channel)
    (initialQueues : replacement.queues = before.queues) (finalQueues : residual.queues = after.queues)
    (otherEndpoints : ∀ role, role ≠ event.subject →
      replacement.endpoints role = before.endpoints role ∧ residual.endpoints role = after.endpoints role)
    (localRun : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
      (endpointTrace event.subject (event :: segment ++ suffix))
      (replacement.endpoints event.subject) (residual.endpoints event.subject)) :
    Run Configuration.step (event :: segment ++ suffix) replacement residual :=
  Configuration.move_earlier_with_local_run run untouched initialQueues finalQueues otherEndpoints localRun

/-- Read a peer-specific subsequence of an endpoint trace. -/
def endpointMessages (direction : Direction) (other : Fin n) (trace : List Act) :
    List (Label × List SortName) :=
  trace.filterMap fun action =>
    if action.direction = direction ∧ action.peer = other then some (action.label, action.sorts) else none

private theorem selected_channel {event : Fifo} {direction : Direction} {channel : Cfsm.Channel n}
    (sameDirection : event.direction = direction) :
    (event.subject = (if direction = .send then channel.sender else channel.receiver) ∧
      peer event = (if direction = .send then channel.receiver else channel.sender)) ↔
    event.channel = channel := by
  refine ⟨?_, ?_⟩
  · rintro ⟨subject, other⟩
    let representative : Fifo := ⟨direction, channel, event.message⟩
    have sampleSubject : representative.subject =
        (if direction = .send then channel.sender else channel.receiver) := by
      cases direction <;> rfl
    have samplePeer : peer representative =
        (if direction = .send then channel.receiver else channel.sender) := by
      cases direction <;> rfl
    have sameKey := Cfsm.Event.key_of_subject_peer (second := representative) sameDirection
      (subject.trans sampleSubject.symm) (other.trans samplePeer.symm)
    exact congrArg Prod.snd sameKey
  · intro rfl
    cases direction <;> simp [Cfsm.Event.subject, peer, sameDirection]

/-- Filtering a local trace by peer and direction recovers the corresponding
messages of the global trace. -/
theorem endpointMessages_endpointTrace (direction : Direction) (channel : Cfsm.Channel n) (trace : List Fifo) :
    endpointMessages direction (if direction = .send then channel.receiver else channel.sender)
      (endpointTrace (if direction = .send then channel.sender else channel.receiver) trace) =
    Cfsm.channelMessages direction channel trace := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    by_cases sameDirection : event.direction = direction
    · by_cases onChannel : event.channel = channel
      · obtain ⟨subject, other⟩ := (selected_channel sameDirection).mpr onChannel
        simp [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages,
          sameDirection, onChannel, subject, other] at ih ⊢
        rw [ih]
      · by_cases subject : event.subject = (if direction = .send then channel.sender else channel.receiver)
        · have other : peer event ≠ (if direction = .send then channel.receiver else channel.sender) :=
            fun same => onChannel ((selected_channel sameDirection).mp ⟨subject, same⟩)
          simpa [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages,
            sameDirection, onChannel, subject, other] using ih
        · simpa [endpointTrace, endpointMessages, Cfsm.channelMessages,
            sameDirection, onChannel, subject] using ih
    · by_cases subject : event.subject = (if direction = .send then channel.sender else channel.receiver) <;>
        simpa [endpointTrace, endpointMessages, endpointAction, Cfsm.channelMessages, sameDirection, subject] using ih

theorem Configuration.queue_balance {before after : Configuration n Label SortName}
    {trace : List Fifo} (run : Run Configuration.step trace before after) (channel : Cfsm.Channel n) :
    before.queues channel ++ Cfsm.channelMessages .send channel trace =
      Cfsm.channelMessages .receive channel trace ++ after.queues channel :=
  Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) run channel

end Mpst.Scoped.Async
