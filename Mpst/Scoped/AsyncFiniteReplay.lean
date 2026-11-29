import Mpst.Scoped.AsyncFairReplay
import Mpst.Scoped.AsyncMatchedPrefix

namespace Mpst.Scoped.Async

open Local.Async (Action Path Refines)

variable {n : Nat} {Label SortName : Type}

local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Buffers" => Cfsm.Queues n (Label × List SortName)
private theorem split_at_endpoint_action (hole : Fin n) {trace : List Fifo}
    {skipped rest : List Act} {action : Act}
    (view : endpointTrace hole trace = skipped ++ action :: rest) :
    ∃ segment event suffix, trace = segment ++ event :: suffix ∧
      event.subject = hole ∧ endpointAction event = action ∧
      endpointTrace hole segment = skipped ∧ endpointTrace hole suffix = rest := by
  induction trace generalizing skipped with
  | nil =>
    cases skipped <;> cases view
  | cons next trace ih =>
    by_cases active : next.subject = hole
    · simp only [endpointTrace, List.filterMap_cons, active, ite_true] at view
      cases skipped with
      | nil =>
        obtain ⟨matchAction, after⟩ := List.cons.inj view
        exact ⟨[], next, trace, rfl, active, matchAction, rfl, after⟩
      | cons first passed =>
        obtain ⟨matchAction, remainder⟩ := List.cons.inj view
        obtain ⟨segment, event, suffix, rfl, actor, actionEq, before, after⟩ := ih remainder
        refine ⟨next :: segment, event, suffix, rfl, actor, actionEq, ?_, after⟩
        simp only [endpointTrace, List.filterMap_cons, active, ite_true, matchAction]
        exact congrArg (_ :: ·) before
    · simp only [endpointTrace, List.filterMap_cons, ite_eq_right active] at view
      obtain ⟨segment, event, suffix, rfl, actor, actionEq, before, after⟩ := ih view
      exact ⟨next :: segment, event, suffix, rfl, actor, actionEq, by
        simpa only [endpointTrace, List.filterMap_cons, ite_eq_right active] using before, after⟩

private theorem event_visible {hole : Fin n} {trace : List Fifo} {event : Fifo}
    (member : event ∈ trace) (active : event.subject = hole) :
    endpointAction event ∈ endpointTrace hole trace :=
  List.mem_filterMap.mpr ⟨event, member, by simp only [active, ite_true]⟩

private theorem move_matched_send {hole : Fin n} {segment suffix : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole) (sends : event.direction = .send)
    (run : Run Cfsm.QueueStep (segment ++ event :: suffix) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    Run Cfsm.QueueStep (event :: (segment ++ suffix)) before after := by
  apply Cfsm.QueueStep.move_send_earlier sends run
  intro other member direction channel
  have sameSubject : other.subject = hole := by
    simpa only [Cfsm.Event.subject, sends, direction, channel] using actor
  have can := legal _ (event_visible member sameSubject)
  have impossible : Direction.send = .receive ∨ event.channel.receiver ≠ event.channel.receiver := by
    simpa only [endpointAction, Action.CanOvertake, sends, direction, Async.peer, channel] using can
  rcases impossible with illegal | illegal
  · cases illegal
  · exact illegal rfl

private def actsAt (hole : Fin n) (event : Fifo) : Bool := decide (event.subject = hole)

private theorem defer_matched_inputs {hole : Fin n} {segment : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole) (reads : event.direction = .receive)
    (run : Run Cfsm.QueueStep (segment ++ [event]) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    Run Cfsm.QueueStep
      (segment.filter (fun step => !actsAt hole step) ++ [event] ++ segment.filter (actsAt hole)) before after := by
  apply Cfsm.QueueStep.defer_receives (actsAt hole) run
  · intro step belongs selected
    have actor : step.subject = hole := of_decide_eq_true selected
    have could : step.direction = .receive ∧ peer event ≠ peer step := by
      simpa only [endpointAction, Action.CanOvertake, reads] using legal _ (event_visible belongs actor)
    exact could.1
  · intro step belongs selected other later receives same
    have active : step.subject = hole := of_decide_eq_true selected
    have could : step.direction = .receive ∧ peer event ≠ peer step := by
      simpa only [endpointAction, Action.CanOvertake, reads] using legal _ (event_visible belongs active)
    have direction : step.direction = .receive := could.1
    rcases List.mem_append.mp later with kept | last
    · have otherActive : other.subject = hole := by
        simpa only [Cfsm.Event.subject, direction, receives, same] using active
      have survives := (List.mem_filter.mp kept).2
      simp [actsAt, otherActive] at survives
    · obtain rfl := List.mem_singleton.mp last
      exact could.2 (by simp only [Async.peer, reads, direction, same])

private theorem expose_matched_action {hole : Fin n} {segment suffix : List Fifo} {event : Fifo}
    {before after : Buffers} (actor : event.subject = hole)
    (run : Run Cfsm.QueueStep (segment ++ event :: suffix) before after)
    (legal : ∀ action ∈ endpointTrace hole segment, (endpointAction event).CanOvertake action) :
    ∃ first remaining middle,
      Run Cfsm.QueueStep first before middle ∧ Run Cfsm.QueueStep remaining middle after ∧
      endpointTrace hole first = [endpointAction event] ∧
      endpointTrace hole remaining = endpointTrace hole segment ++ endpointTrace hole suffix ∧
      ∀ role, role ≠ hole → endpointTrace role (first ++ remaining) = endpointTrace role (segment ++ event :: suffix) := by
  have visits : endpointTrace hole [event] = [endpointAction event] := by
    simp [endpointTrace, actor]
  cases direction : event.direction with
  | send =>
    have reordered := move_matched_send actor direction run legal
    cases reordered with
    | cons sends later =>
      refine ⟨[event], segment ++ suffix, _, .cons sends .empty, later, visits, endpointTrace_append .., ?_⟩
      intro role away
      have idle : event.subject ≠ role := actor ▸ Ne.symm away
      simp only [List.singleton_append, endpointTrace, List.filterMap_cons, List.filterMap_append, ite_eq_right idle]
  | receive =>
    have ordered : Run Cfsm.QueueStep ((segment ++ [event]) ++ suffix) before after := by
      simpa only [List.append_assoc, List.singleton_append] using run
    obtain ⟨middle, preceding, rest⟩ := Run.split_append (segment ++ [event]) ordered
    let keeps := segment.filter (fun step => !actsAt hole step)
    let defers := segment.filter (actsAt hole)
    have reordered : Run Cfsm.QueueStep ((keeps ++ [event]) ++ defers) before middle :=
      defer_matched_inputs actor direction preceding legal
    obtain ⟨now, early, late⟩ := Run.split_append (keeps ++ [event]) reordered
    refine ⟨keeps ++ [event], defers ++ suffix, now, early, late.append rest, ?_, ?_, ?_⟩
    · have idle : endpointTrace hole keeps = [] := endpointTrace_filter_of_constant _ _ _ false
        (fun step same => by simp [actsAt, same])
      simp only [endpointTrace_append, idle, visits, List.nil_append]
    · have visible : endpointTrace hole defers = endpointTrace hole segment :=
        endpointTrace_filter_of_constant _ _ _ true (fun step same => by simp [actsAt, same])
      rw [endpointTrace_append, visible]
    · intro role away
      have visible : endpointTrace role keeps = endpointTrace role segment :=
        endpointTrace_filter_of_constant _ _ _ true (fun step same => by simp [actsAt, same, away])
      have delayed : endpointTrace role defers = [] :=
        endpointTrace_filter_of_constant _ _ _ false (fun step same => by simp [actsAt, same, away])
      have idle : endpointTrace role [event] = [] := by simp [endpointTrace, actor, Ne.symm away]
      rw [endpointTrace_append, endpointTrace_append, endpointTrace_append, visible, delayed, idle,
        List.nil_append, List.append_nil]
      simp only [endpointTrace, List.filterMap_append, List.filterMap_cons, actor, ite_eq_right (Ne.symm away)]

/-- Replay the matched actions up to a cut, retaining the unmatched
actions in the remaining queue trace. The entire replay preserves the
other participants' traces and final buffers. -/
theorem exists_fifo_queue_cut_of_matches (hole : Fin n)
    {performed tested pending : List Act} {trace : List Fifo} {before after : Buffers}
    (run : Run Cfsm.QueueStep trace before after) (view : endpointTrace hole trace = tested)
    (matched : Local.Async.Refinement.MatchesPrefix performed tested pending) :
    ∃ first last middle, Run Cfsm.QueueStep first before middle ∧ Run Cfsm.QueueStep last middle after ∧
      endpointTrace hole first = performed ∧ endpointTrace hole last = pending ∧
      ∀ role, role ≠ hole → endpointTrace role (first ++ last) = endpointTrace role trace := by
  induction matched generalizing trace before with
  | empty tested => exact ⟨[], trace, before, .empty, run, rfl, view, fun _ _ => rfl⟩
  | advance action skipped later legal _ ih =>
    obtain ⟨segment, event, suffix, rfl, actor, actionEq, beforeOrder, afterOrder⟩ :=
      split_at_endpoint_action hole view
    have couldCross (prior : Act) (belongs : prior ∈ endpointTrace hole segment) :
        (endpointAction event).CanOvertake prior := by
      rw [actionEq]
      exact legal prior (beforeOrder ▸ belongs)
    obtain ⟨starts, remaining, _, early, rest, earlyOrder, restOrder, otherRoles⟩ :=
      expose_matched_action actor run couldCross
    rw [beforeOrder, afterOrder] at restOrder
    obtain ⟨first, last, cut, placed, pendingRun, firstOrder, pendingOrder, peersUnchanged⟩ := ih rest restOrder
    refine ⟨starts ++ first, last, cut, early.append placed, pendingRun, ?_, pendingOrder, ?_⟩
    · rw [endpointTrace_append, earlyOrder, firstOrder, actionEq]
      rfl
    · intro role away
      rw [List.append_assoc, endpointTrace_append, peersUnchanged role away, ← endpointTrace_append]
      exact otherRoles role away

/-- A finite SISO refinement can replay the queues of a finite execution.
The replacement has the refined action order, the other participants
retain their traces, and the final buffers agree. -/
theorem exists_fifo_queue_replay_of_refines (hole : Fin n) (desired : List Act)
    {trace : List Fifo} {before after : Buffers} (run : Run Cfsm.QueueStep trace before after)
    (related : Refines (Path.prepend desired .end) (Path.prepend (endpointTrace hole trace) .end)) :
    ∃ replay, Run Cfsm.QueueStep replay before after ∧ endpointTrace hole replay = desired ∧
      ∀ role, role ≠ hole → endpointTrace role replay = endpointTrace role trace := by
  obtain ⟨first, last, _, placed, remaining, firstOrder, lastOrder, peers⟩ :=
    exists_fifo_queue_cut_of_matches hole run rfl related.matches_finite
  refine ⟨first ++ last, placed.append remaining, ?_, peers⟩
  rw [endpointTrace_append, firstOrder, lastOrder, List.append_nil]

end Mpst.Scoped.Async
