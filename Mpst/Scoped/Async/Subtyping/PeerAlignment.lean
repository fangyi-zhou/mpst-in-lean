import Mpst.Scoped.Async.Execution.FairPrefix
import Mpst.Scoped.Async.Execution.Liveness

namespace Mpst.Scoped.Async

open Local.Async (Action Follows Path Refines)

variable {n : Nat} {Label SortName State Control : Type}
variable {step : FifoEvent n Label SortName → State → State → Prop}
variable {transition : EndpointTransition n Label SortName Control}
variable {observe : Local.Observe (Fin n) Label SortName Control}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "LocalMove" => EndpointTransition.onAction transition
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private theorem list_prefix_of_path_extension {first second : List Act} {firstTail secondTail : Path Act}
    (covers : (Path.prepend first firstTail).Extends (Path.prepend second secondTail))
    (length : first.length ≤ second.length) : first <+: second := by
  induction first generalizing second with
  | nil => exact List.nil_prefix
  | cons a front ih =>
    cases second with
    | nil => simp at length
    | cons b back =>
      have same : a = b := Option.some.inj (covers 0 b rfl)
      subst b
      have follows : (Path.prepend front firstTail).Extends (Path.prepend back secondTail) :=
        fun index action occurs => covers (index + 1) action occurs
      obtain ⟨rest, equal⟩ := ih follows (Nat.le_of_succ_le_succ length)
      exact ⟨rest, congrArg (a :: ·) equal⟩

private theorem endpoint_prefix_of_count {run reference : Cfsm.Execution step} {role : Fin n} {tested performed : Nat}
    (covers : (endpointPath reference role 0).Extends (endpointPath run role 0))
    (count : (endpointTrace role (reference.traceBefore tested)).length ≤
      (endpointTrace role (run.traceBefore performed)).length) :
    endpointTrace role (reference.traceBefore tested) <+: endpointTrace role (run.traceBefore performed) := by
  rw [endpointPath_prepend_traceBefore reference role tested, endpointPath_prepend_traceBefore run role performed] at covers
  exact list_prefix_of_path_extension covers count

private theorem queue_head_of_common_prefixes {run reference : ProductExec} {channel : Cfsm.Channel n}
    {tested performed : Nat} {message : Label × List SortName} {rest : List (Label × List SortName)}
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sends : Cfsm.channelMessages .send channel (reference.traceBefore tested) <+:
      Cfsm.channelMessages .send channel (run.traceBefore performed))
    (receives : Cfsm.channelMessages .receive channel (run.traceBefore performed) =
      Cfsm.channelMessages .receive channel (reference.traceBefore tested))
    (head : (reference.states tested).queues channel = message :: rest) :
    ∃ remaining, (run.states performed).queues channel = message :: remaining := by
  obtain ⟨extra, sendsEq⟩ := sends
  have expected := Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) (reference.traceBefore_runs tested) channel
  have actual := Cfsm.queue_balance Configuration.queues (fun moved => moved.2.2) (run.traceBefore_runs performed) channel
  rw [head] at expected
  rw [initial, ← sendsEq, ← List.append_assoc, expected, List.append_assoc, receives] at actual
  exact ⟨rest ++ extra, (List.append_cancel_left actual).symm⟩

private theorem endpoint_trace_grows_of_event {run : Cfsm.Execution step} {event : Fifo} {time later : Nat} {role : Fin n}
    (laterThan : time ≤ later) (fired : run.events later = some event) (owned : event.subject = role) :
    (endpointTrace role (run.traceBefore time)).length + 1 ≤
      (endpointTrace role (run.traceBefore (later + 1))).length := by
  have prefixAt := ((run.traceBefore_prefix laterThan).filterMap
    (fun action => if action.subject = role then some (endpointAction action) else none)).length_le
  change (endpointTrace role (run.traceBefore time)).length ≤
    (endpointTrace role (run.traceBefore later)).length at prefixAt
  rw [Cfsm.Execution.traceBefore_succ, fired, Option.toList_some, endpointTrace_append]
  have visits : endpointTrace role [event] = [endpointAction event] := by simp [endpointTrace, owned]
  rw [visits, List.length_append]
  exact Nat.add_le_add_right prefixAt 1

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

private theorem reference_peer_step_occurs_with {run reference : ProductExec} {event : Fifo} {tested time : Nat}
    (fair : run.Fair) (fired : reference.events tested = some event)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameType : (run.states 0).endpoints event.subject = (reference.states 0).endpoints event.subject)
    (valid : observe.Unambiguous ((run.states 0).endpoints event.subject))
    (covers : (endpointPath reference event.subject 0).Extends (endpointPath run event.subject 0))
    (earlier : endpointTrace event.subject (reference.traceBefore tested) <+:
      endpointTrace event.subject (run.traceBefore time))
    (sent : Cfsm.channelMessages .send event.channel (reference.traceBefore tested) <+:
      Cfsm.channelMessages .send event.channel (run.traceBefore time)) :
    ∃ later, time ≤ later ∧ endpointTrace event.subject (reference.traceBefore (tested + 1)) <+:
      endpointTrace event.subject (run.traceBefore later) := by
  have growsExactly : (endpointTrace event.subject (reference.traceBefore (tested + 1))).length =
      (endpointTrace event.subject (reference.traceBefore tested)).length + 1 := by
    rw [Cfsm.Execution.traceBefore_succ, fired, Option.toList_some, endpointTrace_append]
    simp [endpointTrace]
  by_cases occurs : (endpointTrace event.subject (reference.traceBefore (tested + 1))).length ≤
      (endpointTrace event.subject (run.traceBefore time)).length
  · exact ⟨time, Nat.le_refl _, endpoint_prefix_of_count covers occurs⟩
  have count : (endpointTrace event.subject (reference.traceBefore tested)).length =
      (endpointTrace event.subject (run.traceBefore time)).length := by
    have before := earlier.length_le
    omega
  have sameTrace := List.IsPrefix.eq_of_length earlier count
  have now := endpoint_eq_of_same_trace_with functional steps sameType valid sameTrace.symm
  have checked := Cfsm.Execution.event_step fired
  have localMove := checked.1
  rw [← now] at localMove
  have receives : event.direction = .receive → ∃ rest, (run.states time).queues event.channel = event.message :: rest := by
    intro direction
    have actor : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, direction]
    have sameReceives : Cfsm.channelMessages .receive event.channel (run.traceBefore time) =
        Cfsm.channelMessages .receive event.channel (reference.traceBefore tested) := by
      rw [← endpointMessages_endpointTrace .receive, ← endpointMessages_endpointTrace .receive]
      change endpointMessages .receive event.channel.sender (endpointTrace event.channel.receiver (run.traceBefore time)) =
        endpointMessages .receive event.channel.sender (endpointTrace event.channel.receiver (reference.traceBefore tested))
      rw [← actor, sameTrace]
    have head : (reference.states tested).queues event.channel =
        event.message :: (reference.states (tested + 1)).queues event.channel := by
      simpa only [direction] using checked.2.2.1
    exact queue_head_of_common_prefixes initial sent sameReceives head
  obtain ⟨next, enabled⟩ := Configuration.enabled_of_endpoint_step_with localMove receives
  obtain ⟨stepTime, bound, actual, fires, serves⟩ := fair time event next enabled
  have own : actual.subject = event.subject := by simp [Cfsm.Event.subject, serves.1, serves.2.1]
  have increase := endpoint_trace_grows_of_event bound fires own
  have afterBound : (endpointTrace event.subject (reference.traceBefore (tested + 1))).length ≤
      (endpointTrace event.subject (run.traceBefore (stepTime + 1))).length := by omega
  exact ⟨stepTime + 1, Nat.le_trans bound (Nat.le_succ _), endpoint_prefix_of_count covers afterBound⟩

/-- Once the hole executes a refining path, the unchanged peers in a fair
replacement cannot stop short of a compatible reference execution.
The proof follows reference events in order, using FIFO accounting to
enable each peer's next missing action. -/
theorem peer_paths_eq_of_reference_extensions_with {run reference : ProductExec} {hole : Fin n}
    (fair : run.Fair)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (covers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0)) :
    ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0 := by
  have compatible (tested : Nat) :
      ∃ time, ∀ role, role ≠ hole → endpointTrace role (reference.traceBefore tested) <+:
        endpointTrace role (run.traceBefore time) := by
    induction tested with
    | zero => exact ⟨0, fun _ _ => List.nil_prefix⟩
    | succ tested ih =>
      obtain ⟨time, prior⟩ := ih
      cases fires : reference.events tested with
      | none =>
        refine ⟨time, fun role outside => ?_⟩
        simpa only [Cfsm.Execution.traceBefore_succ, fires, Option.toList_none, List.append_nil] using prior role outside
      | some event =>
        have idle (role : Fin n) (inactive : event.subject ≠ role) :
            endpointTrace role (reference.traceBefore (tested + 1)) =
              endpointTrace role (reference.traceBefore tested) := by
          rw [Cfsm.Execution.traceBefore_succ, fires, Option.toList_some, endpointTrace_append]
          simp [endpointTrace, inactive]
        by_cases atHole : event.subject = hole
        · exact ⟨time, fun role outside => idle role (fun same => outside (same.symm.trans atHole)) ▸ prior role outside⟩
        · have sendAhead : ∃ later, time ≤ later ∧
              Cfsm.channelMessages .send event.channel (reference.traceBefore tested) <+:
                Cfsm.channelMessages .send event.channel (run.traceBefore later) := by
            by_cases sender : event.channel.sender = hole
            · have relatedSender : Refines (endpointPath run event.channel.sender 0)
                    (endpointPath reference event.channel.sender 0) := sender.symm ▸ related
              obtain ⟨delivered, exactSends⟩ := sends_at_refined_endpoint event.channel relatedSender tested
              refine ⟨max time delivered, Nat.le_max_left _ _, ?_⟩
              rw [exactSends]
              exact (run.traceBefore_prefix (Nat.le_max_right _ _)).filterMap _
            · refine ⟨time, Nat.le_refl _, ?_⟩
              rw [← endpointMessages_endpointTrace .send, ← endpointMessages_endpointTrace .send]
              exact (prior event.channel.sender sender).filterMap _
          obtain ⟨supply, grows, enough⟩ := sendAhead
          have current := (prior event.subject atHole).trans ((run.traceBefore_prefix grows).filterMap _)
          obtain ⟨later, continues, aligned⟩ :=
            reference_peer_step_occurs_with functional steps fair fires initial (sameTypes event.subject atHole)
              (valid event.subject) (covers event.subject atHole) current enough
          refine ⟨later, fun role outside => ?_⟩
          by_cases acted : role = event.subject
          · subst role
            exact aligned
          · rw [idle role (Ne.symm acted)]
            exact (prior role outside).trans ((run.traceBefore_prefix (Nat.le_trans grows continues)).filterMap _)
  intro role outside
  have backward : (endpointPath run role 0).Extends (endpointPath reference role 0) :=
    endpointPath_extends_of_cofinal_traces (fun time => by
      obtain ⟨later, covered⟩ := compatible time
      exact ⟨later, covered role outside⟩)
  apply Path.ext
  funext index
  cases actual : (endpointPath run role 0).atIndex index with
  | some action => exact (covers role outside index action actual).symm
  | none =>
    cases tested : (endpointPath reference role 0).atIndex index with
    | none => rfl
    | some action =>
      have present := backward index action tested
      rw [actual] at present
      cases present

/-- A compatible live reference supplies liveness to a fair replacement.
The reference peer paths need only extend the observed replacement run.
Fairness forces full alignment, including at the refined endpoint. -/
theorem live_of_compatible_reference_with {run reference : ProductExec} {hole : Fin n} {path : Path Act}
    (fair : run.Fair)
    (live : reference.Live Configuration.queues
      (Configuration.waitingWith transition))
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (follows : Follows observe ((run.states 0).endpoints hole) path)
    (related : Refines path (endpointPath reference hole 0))
    (coversHole : path.Extends (endpointPath run hole 0))
    (coversPeers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0))
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows observe ((reference.states 0).endpoints role) (endpointPath reference role 0)) :
    run.Live Configuration.queues (Configuration.waitingWith transition) := by
  have atHole := endpointPath_eq_of_refined_extension_with functional steps fair initial (fun role outside => (sameTypes role outside).symm)
    valid follows related coversHole coversPeers
  have actual : Refines (endpointPath run hole 0) (endpointPath reference hole 0) := atHole.symm ▸ related
  have atPeers := peer_paths_eq_of_reference_extensions_with functional steps fair initial sameTypes actual valid coversPeers
  exact live_of_aligned_initial_paths_with functional steps live initial sameTypes actual atPeers valid referenceMaximal (atHole.symm ▸ follows)
end Observed

theorem peer_paths_eq_of_reference_extensions {run reference : Exec} {hole : Fin n}
    (fair : run.Fair)
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (related : Refines (endpointPath run hole 0) (endpointPath reference hole 0))
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (covers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0)) :
    ∀ role, role ≠ hole → endpointPath run role 0 = endpointPath reference role 0 :=
  peer_paths_eq_of_reference_extensions_with Local.observes_functional Local.observes_step_iff
    fair initial sameTypes related (fun role => (valid role).observed) covers

theorem live_of_compatible_reference {run reference : Exec} {hole : Fin n} {path : Path Act}
    (fair : run.Fair)
    (live : reference.Live Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender))
    (initial : (run.states 0).queues = (reference.states 0).queues)
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = (reference.states 0).endpoints role)
    (follows : Follows Local.observes ((run.states 0).endpoints hole) path)
    (related : Refines path (endpointPath reference hole 0))
    (coversHole : path.Extends (endpointPath run hole 0))
    (coversPeers : ∀ role, role ≠ hole → (endpointPath reference role 0).Extends (endpointPath run role 0))
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (referenceMaximal : ∀ role, role ≠ hole →
      Follows Local.observes ((reference.states 0).endpoints role) (endpointPath reference role 0)) :
    run.Live Configuration.queues (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) :=
  live_of_compatible_reference_with Local.observes_functional Local.observes_step_iff
    fair live initial sameTypes follows related coversHole coversPeers
    (fun role => (valid role).observed) referenceMaximal


end Mpst.Scoped.Async
