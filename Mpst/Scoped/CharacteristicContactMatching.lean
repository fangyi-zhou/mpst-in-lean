import Mpst.Scoped.CharacteristicFiniteReplay
import Mpst.Theory.FifoQueueExecution

namespace Mpst.Scoped.Global

open Scoped.Local.Async

variable {n : Nat} {Label SortName : Type}

local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "L" => Async.Endpoint n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "Buffers" => Cfsm.Queues n (Label × List SortName)

private def contactAction (event : Fifo) : Act :=
  ⟨opposite event.direction, event.subject, event.message.1, event.message.2⟩

private def contacts (hole : Fin n) (trace : List Fifo) : List Act :=
  trace.filterMap fun event => if Async.peer event = hole then some (contactAction event) else none

private theorem contacts_agree (hole : Fin n) (trace : List Fifo) :
    contacts hole trace = (contactTrace hole trace).map LocalAction.toAsyncAction := by
  induction trace with
  | nil => rfl
  | cons event rest ih =>
    by_cases onHole : Async.peer event = hole
    · simp only [contacts, contactTrace, List.filterMap_cons, ite_eq_left onHole, List.map_cons] at ih ⊢
      exact congrArg (_ :: ·) ih
    · simpa only [contacts, contactTrace, List.filterMap_cons, ite_eq_right onHole] using ih

/-- Read the peers' contacts with the hole as tester actions, in the exact
order they occurred in the FIFO execution. -/
noncomputable def contactPath {State : Type} {step : Fifo → State → State → Prop}
    (run : Cfsm.Execution step) (hole : Fin n) (start : Nat) : Path Act :=
  run.projectedPath (fun event => Async.peer event = hole) contactAction start

theorem contactPath_prepend_traceBefore {State : Type} {step : Fifo → State → State → Prop}
    (run : Cfsm.Execution step) (hole : Fin n) (cut : Nat) :
    contactPath run hole 0 =
      Path.prepend ((contactTrace hole (run.traceBefore cut)).map LocalAction.toAsyncAction)
        (contactPath (run.suffix cut) hole 0) := by
  rw [contactPath, Cfsm.Execution.projectedPath_prepend_traceBefore run _ _ cut, ← contacts_agree]
  rw [contactPath, Cfsm.Execution.projectedPath_suffix, Nat.add_zero]
  simp only [Cfsm.Execution.projectedTrace_eq_filterMap, contacts]

private theorem contacts_append (hole : Fin n) (first rest : List Fifo) :
    contacts hole (first ++ rest) = contacts hole first ++ contacts hole rest := List.filterMap_append

private theorem contacts_cons {hole : Fin n} {event : Fifo} {rest : List Fifo} (active : Async.peer event = hole) :
    contacts hole (event :: rest) = contactAction event :: contacts hole rest := by
  simp only [contacts, List.filterMap_cons, active, ite_true]

private theorem contacts_skip {hole : Fin n} {event : Fifo} {rest : List Fifo} (away : Async.peer event ≠ hole) :
    contacts hole (event :: rest) = contacts hole rest := by
  simp only [contacts, List.filterMap_cons, ite_eq_right away]

private theorem endpoint_cons {hole : Fin n} {event : Fifo} {rest : List Fifo} (active : event.subject = hole) :
    Async.endpointTrace hole (event :: rest) = Async.endpointAction event :: Async.endpointTrace hole rest := by
  simp only [Async.endpointTrace, List.filterMap_cons, active, ite_true]

private theorem endpoint_skip {hole : Fin n} {event : Fifo} {rest : List Fifo} (away : event.subject ≠ hole) :
    Async.endpointTrace hole (event :: rest) = Async.endpointTrace hole rest := by
  simp only [Async.endpointTrace, List.filterMap_cons, ite_eq_right away]

private theorem contacts_visible {hole : Fin n} {action : Act} {trace : List Fifo}
    (member : action ∈ contacts hole trace) :
    ∃ event ∈ trace, Async.peer event = hole ∧ contactAction event = action := by
  obtain ⟨event, inTrace, selected⟩ := List.mem_filterMap.mp member
  exact ⟨event, inTrace, by simpa using selected⟩

private theorem hole_action_visible {hole : Fin n} {action : Act} {trace : List Fifo}
    (member : action ∈ Async.endpointTrace hole trace) :
    ∃ event ∈ trace, event.subject = hole ∧ Async.endpointAction event = action := by
  obtain ⟨event, inTrace, selected⟩ := List.mem_filterMap.mp member
  exact ⟨event, inTrace, by simpa using selected⟩

private theorem hole_action_present {hole : Fin n} {event : Fifo} {trace : List Fifo}
    (member : event ∈ trace) (active : event.subject = hole) :
    Async.endpointAction event ∈ Async.endpointTrace hole trace :=
  List.mem_filterMap.mpr ⟨event, member, by simp [active]⟩

private theorem same_channel_of_hole_action {first second : Fifo}
    (subject : first.subject = second.subject) (action : Async.endpointAction first = Async.endpointAction second) :
    first.channel = second.channel :=
  congrArg Prod.snd (Cfsm.Event.key_of_subject_peer
    (congrArg Action.direction action) subject (congrArg Action.peer action))

private theorem prefix_without_hole {hole : Fin n} {front rest : List Fifo} {first : Act} {later : List Act}
    {representative : Fifo} (path : Async.endpointTrace hole (front ++ rest) = first :: later)
    (active : representative.subject = hole) (same : Async.endpointAction representative = first)
    (before : ∀ event ∈ front, event.subject = hole → event.channel ≠ representative.channel) :
    Async.endpointTrace hole front = [] := by
  cases history : Async.endpointTrace hole front with
  | nil => rfl
  | cons head tail =>
    rw [Async.endpointTrace_append, history, List.cons_append] at path
    obtain ⟨rfl, _⟩ := List.cons.inj path
    obtain ⟨event, member, actor, action⟩ := hole_action_visible (history.symm ▸ List.mem_cons_self)
    exact (before event member actor (same_channel_of_hole_action (actor.trans active.symm)
      (action.trans same.symm))).elim

private theorem cannot_receive_before_hole_sends {hole : Fin n} {trace : List Fifo} {after : Buffers}
    (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues after)
    (idle : Async.endpointTrace hole trace = []) :
    ∀ event ∈ trace, event.direction = .receive → event.channel.sender ≠ hole := by
  intro event member reads same
  have noSends : Cfsm.channelMessages .send event.channel trace = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro message present
    obtain ⟨prior, inTrace, recorded⟩ := List.mem_filterMap.mp present
    have onChannel : (prior.direction = .send ∧ prior.channel = event.channel) ∧ prior.message = message := by
      simpa using recorded
    have active : prior.subject = hole := by
      simp [Cfsm.Event.subject, onChannel.1.1, onChannel.1.2, same]
    exact List.not_mem_nil (idle ▸ hole_action_present inTrace active)
  have balance := Cfsm.queue_balance id (fun move => move) run event.channel
  simp only [noSends] at balance
  have found : event.message ∈ Cfsm.channelMessages .receive event.channel trace :=
    List.mem_filterMap.mpr ⟨event, member, by simp [reads]⟩
  rw [(List.append_eq_nil_iff.mp balance.symm).1] at found
  exact List.not_mem_nil found

private theorem empty_contacts_of_idle_hole {hole : Fin n} {trace : List Fifo}
    (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues Cfsm.emptyQueues) (idle : Async.endpointTrace hole trace = []) :
    contacts hole trace = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro action member
  obtain ⟨event, present, atHole, _⟩ := contacts_visible member
  obtain ⟨front, middle, rest, message, shape, _, _⟩ :=
    Cfsm.QueueStep.first_message_pair run (channel := event.channel) rfl rfl ⟨event, present, rfl⟩
  cases direction : event.direction
  · have receiver : event.channel.receiver = hole := by simpa only [Async.peer, direction] using atHole
    have reads : (⟨.receive, event.channel, message⟩ : Fifo) ∈ trace := by
      rw [shape]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    exact List.not_mem_nil (idle ▸ hole_action_present reads receiver)
  · have sender : event.channel.sender = hole := by simpa only [Async.peer, direction] using atHole
    have sends : (⟨.send, event.channel, message⟩ : Fifo) ∈ trace := by
      rw [shape]
      exact List.mem_append_right _ List.mem_cons_self
    exact List.not_mem_nil (idle ▸ hole_action_present sends sender)

private theorem send_crosses_contacts {hole : Fin n} {channel : Cfsm.Channel n} {message : Label × List SortName}
    {front middle : List Fifo} (atHole : channel.sender = hole)
    (untouched : ∀ event ∈ front, event.channel ≠ channel)
    (noEarlierReceive : ∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel) :
    ∀ action ∈ contacts hole front ++ contacts hole middle,
      (Async.endpointAction (⟨.send, channel, message⟩ : Fifo)).CanOvertake action := by
  intro action member
  have allowed {trace : List Fifo}
      (only : ∀ event ∈ trace, event.direction = .receive → event.channel ≠ channel)
      (visible : action ∈ contacts hole trace) :
      (Async.endpointAction (⟨.send, channel, message⟩ : Fifo)).CanOvertake action := by
    obtain ⟨event, inTrace, atPeer, rfl⟩ := contacts_visible visible
    rcases event with ⟨direction, actual, signature⟩
    cases direction
    · exact .inl rfl
    · refine .inr (fun same => only ⟨.receive, actual, signature⟩ inTrace rfl ?_)
      change channel.receiver = actual.receiver at same
      change actual.sender = hole at atPeer
      cases actual
      cases channel
      simp only at *
      subst_vars
      rfl
  exact (List.mem_append.mp member).elim (allowed (fun event member _ => untouched event member))
    (allowed noEarlierReceive)

private theorem receive_crosses_contacts {hole : Fin n} {channel : Cfsm.Channel n} {message : Label × List SortName}
    {front : List Fifo} {after : Buffers} (atHole : channel.receiver = hole)
    (run : Run Cfsm.QueueStep front Cfsm.emptyQueues after) (idle : Async.endpointTrace hole front = [])
    (untouched : ∀ event ∈ front, event.channel ≠ channel) :
    ∀ action ∈ contacts hole front,
      (Async.endpointAction (⟨.receive, channel, message⟩ : Fifo)).CanOvertake action := by
  intro action member
  obtain ⟨event, present, otherSide, rfl⟩ := contacts_visible member
  rcases event with ⟨direction, actual, signature⟩
  cases direction
  · refine ⟨rfl, fun same => untouched ⟨.send, actual, signature⟩ present ?_⟩
    change channel.sender = actual.sender at same
    change actual.receiver = hole at otherSide
    cases actual
    cases channel
    simp only at *
    subst_vars
    rfl
  · exact (cannot_receive_before_hole_sends run idle ⟨.receive, actual, signature⟩
      present rfl otherSide).elim

private theorem split_projected_pair {hole : Fin n} {trace front middle rest : List Fifo}
    {event : Fifo} {first : Act} {tail : List Act} {after : Buffers} {message : Label × List SortName}
    (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues after)
    (view : Async.endpointTrace hole trace = first :: tail)
    (active : event.subject = hole) (atFront : Async.endpointAction event = first)
    (shape : trace = front ++ (⟨.send, event.channel, message⟩ : Fifo) ::
      (middle ++ (⟨.receive, event.channel, message⟩ : Fifo) :: rest))
    (untouched : ∀ action ∈ front, action.channel ≠ event.channel)
    (noReceive : ∀ action ∈ middle, action.direction = .receive → action.channel ≠ event.channel) :
    ∃ action skipped remaining,
      Async.endpointTrace hole trace = action :: Async.endpointTrace hole (front ++ middle ++ rest) ∧
      contacts hole trace = skipped ++ action :: remaining ∧
      contacts hole (front ++ middle ++ rest) = skipped ++ remaining ∧
      ∀ prior ∈ skipped, action.CanOvertake prior := by
  let channel := event.channel
  let emit : Fifo := ⟨.send, channel, message⟩
  let take : Fifo := ⟨.receive, channel, message⟩
  have pairShape : trace = front ++ emit :: (middle ++ take :: rest) := shape
  cases direction : event.direction
  · have sender : channel.sender = hole := by simpa only [channel, Cfsm.Event.subject, direction] using active
    have receiver : channel.receiver ≠ hole := fun same => channel.distinct (sender.trans same.symm)
    have emitActs : emit.subject = hole := sender
    have takeInactive : take.subject ≠ hole := receiver
    have takeContact : Async.peer take = hole := sender
    have emitSilent : Async.peer emit ≠ hole := receiver
    have equal : contactAction take = Async.endpointAction emit := rfl
    have noHole := prefix_without_hole (rest := emit :: (middle ++ take :: rest))
      (pairShape ▸ view) active atFront (fun action member _ => untouched action member)
    have own : Async.endpointTrace hole trace =
        Async.endpointAction emit :: Async.endpointTrace hole (front ++ middle ++ rest) := by
      rw [pairShape]
      simp only [Async.endpointTrace_append, endpoint_cons emitActs, endpoint_skip takeInactive,
        noHole, List.nil_append]
    have old : contacts hole trace =
        (contacts hole front ++ contacts hole middle) ++ Async.endpointAction emit :: contacts hole rest := by
      rw [pairShape]
      simp only [contacts_append, contacts_skip emitSilent, contacts_cons takeContact, equal, List.append_assoc]
    refine ⟨_, _, _, own, old, ?_, send_crosses_contacts sender untouched noReceive⟩
    simp only [contacts_append]
  · have receiver : channel.receiver = hole := by simpa only [channel, Cfsm.Event.subject, direction] using active
    have sender : channel.sender ≠ hole := fun same => channel.distinct (same.trans receiver.symm)
    have takeActs : take.subject = hole := receiver
    have emitInactive : emit.subject ≠ hole := sender
    have emitContact : Async.peer emit = hole := receiver
    have takeSilent : Async.peer take ≠ hole := sender
    have equal : contactAction emit = Async.endpointAction take := rfl
    have earlier : trace = (front ++ emit :: middle) ++ take :: rest := by
      rw [pairShape, List.append_assoc, List.cons_append]
    have noHole := prefix_without_hole (rest := take :: rest) (earlier ▸ view) active atFront
      (fun action member actor => by
        rcases List.mem_append.mp member with before | inside
        · exact untouched action before
        · rcases List.mem_cons.mp inside with rfl | between
          · exact (emitInactive actor).elim
          · intro same
            cases side : action.direction
            · have isSender : channel.sender = hole := by simpa only [Cfsm.Event.subject, side, same] using actor
              exact sender isSender
            · exact noReceive action between side same)
    have noEarlierHole : Async.endpointTrace hole front = [] := by
      have noActions := noHole
      rw [Async.endpointTrace_append] at noActions
      exact (List.append_eq_nil_iff.mp noActions).1
    have own : Async.endpointTrace hole trace =
        Async.endpointAction take :: Async.endpointTrace hole (front ++ middle ++ rest) := by
      rw [earlier, Async.endpointTrace_append, noHole]
      have noMiddle : Async.endpointTrace hole middle = [] := by
        rw [Async.endpointTrace_append, noEarlierHole, List.nil_append] at noHole
        simpa only [endpoint_skip emitInactive] using noHole
      simp only [Async.endpointTrace_append, noMiddle, noEarlierHole, List.nil_append, endpoint_cons takeActs]
    have old : contacts hole trace =
        contacts hole front ++ Async.endpointAction take :: contacts hole (middle ++ rest) := by
      rw [pairShape]
      simp only [contacts_append, contacts_skip takeSilent, contacts_cons emitContact, equal]
    obtain ⟨_, prefixRun, _⟩ := (pairShape ▸ run).split_append front
    refine ⟨_, _, _, own, old, ?_, receive_crosses_contacts receiver prefixRun noEarlierHole untouched⟩
    simp only [contacts_append, List.append_assoc]

/-- A drained FIFO trace matches the hole's local actions to the peer
contacts, in their recorded tester order. Every anticipation is legal. -/
theorem matches_contacts_of_drained (hole : Fin n) (trace : List Fifo)
    (run : Run Cfsm.QueueStep trace Cfsm.emptyQueues Cfsm.emptyQueues) :
    Refinement.MatchesPrefix (Async.endpointTrace hole trace)
      ((contactTrace hole trace).map LocalAction.toAsyncAction) [] := by
  rw [← contacts_agree]
  cases view : Async.endpointTrace hole trace with
  | nil => rw [empty_contacts_of_idle_hole run view]; exact .empty []
  | cons first tail =>
    obtain ⟨event, belongs, active, atFront⟩ := hole_action_visible (view.symm ▸ List.mem_cons_self)
    let channel := event.channel
    obtain ⟨front, middle, rest, message, shape, untouched, noReceive⟩ :=
      Cfsm.QueueStep.first_message_pair run (channel := channel) rfl rfl ⟨event, belongs, rfl⟩
    have reduced := Cfsm.QueueStep.cancel_first_message (shape ▸ run) rfl untouched noReceive
    have inductionResult := matches_contacts_of_drained hole (front ++ middle ++ rest) reduced
    rw [← contacts_agree] at inductionResult
    obtain ⟨action, skipped, remaining, own, tested, residual, legal⟩ :=
      split_projected_pair run view active atFront shape untouched noReceive
    rw [← view, own, tested]
    exact .advance action skipped remaining legal (residual ▸ inductionResult)
termination_by trace.length
decreasing_by simp [shape, List.length_append]; omega

private theorem follows_of_closed_run {trace : List Act} {source target : L}
    (walk : Run (fun action => Local.Step action.direction action.peer action.label action.sorts) trace source target)
    (stops : Local.observes target .end) : Follows Local.observes source (Path.prepend trace .end) := by
  induction walk with
  | empty => exact (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, stops⟩)
  | cons move _ ih =>
    exact (Follows.eq_1 _ _ _).mpr (.inr ⟨_, _, rfl, Local.observes_step_iff.mpr move, ih stops⟩)

theorem follows_of_tester_run {trace : List (LocalAction (Fin n) Label SortName)} {source : L}
    (walk : Run localStep trace source .end) :
    Follows Local.observes source (Path.prepend (trace.map LocalAction.toAsyncAction) .end) := by
  apply follows_of_closed_run _ (show Local.observes (.end : L) .end from ⟨_, .end, rfl⟩)
  generalize ending : (Scoped.Term.end : L) = target at walk ⊢
  clear ending
  induction walk with
  | empty => exact .empty
  | cons step _ ih => exact .cons step ih

/-- A live execution of a replacement in a recursion-free characteristic
tester admits a finite rescheduling that terminates with a complete match
of the hole trace and the tester contacts. -/
theorem finite_characteristic_match_of_live [DecidableEq Label]
    {tester : L} {run : Exec} {hole : Fin n}
    (finite : tester.recursionFree) (distinct : peersDistinct hole tester)
    (peers : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : (run.states 0).queues = Cfsm.emptyQueues)
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (holeValid : ((run.states 0).endpoints hole).guarded ∧ ((run.states 0).endpoints hole).distinctLabels ∧
      peersDistinct hole ((run.states 0).endpoints hole))
    (fair : run.Fair)
    (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ (ordered : Exec) (cut : Nat) (tested : List (LocalAction (Fin n) Label SortName)),
      ordered.states 0 = run.states 0 ∧ Async.Reschedules ordered run ∧ ordered.events cut = none ∧
        Local.observes ((ordered.states cut).endpoints hole) .end ∧
        Run localStep tested tester .end ∧
        Refinement.MatchesPrefix (Async.endpointTrace hole (ordered.traceBefore cut))
          (tested.map LocalAction.toAsyncAction) [] := by
  obtain ⟨ordered, cut, tested, begins, _, reordered, _, contactPath, testerRun, ends, drained, stopped⟩ :=
    finite_characteristic_execution finite distinct peers
      (fun channel _ _ => congrFun empty channel) unique holeValid fair live
  have path := ordered.traceBefore_runs cut
  have queueRun := Async.Configuration.queue_run path
  rw [begins, empty, drained] at queueRun
  have matched := matches_contacts_of_drained hole _ queueRun
  rw [contactPath] at matched
  exact ⟨ordered, cut, tested, begins, reordered, stopped, ends hole, testerRun, matched⟩

/-- After a finite rescheduling stops, the original execution reaches the
same state with the same completed trace for each participant. -/
theorem _root_.Mpst.Scoped.Async.Reschedules.replay_stopped_prefix {ordered run : Exec}
    (reschedules : Async.Reschedules ordered run) {cut : Nat} (stopped : ordered.events cut = none) :
    ∃ time, run.states time = ordered.states cut ∧
      ∀ role, Async.endpointTrace role (run.traceBefore time) =
        Async.endpointTrace role (ordered.traceBefore cut) := by
  obtain ⟨common, same, suffix⟩ := reschedules
  let time := max cut common
  have followsCut : cut ≤ time := Nat.le_max_left _ _
  have followsCommon : common ≤ time := Nat.le_max_right _ _
  obtain ⟨sameTraces, sameSuffix⟩ := Async.Reschedules.after same suffix followsCommon
  have stateEq : ordered.states time = run.states time := congrArg (fun run : Exec => run.states 0) sameSuffix
  have unchanged : ordered.traceBefore time = ordered.traceBefore cut := by
    obtain ⟨gap, arrives⟩ := Nat.exists_eq_add_of_le followsCut
    rw [arrives, Cfsm.Execution.traceBefore_add]
    have empty : (ordered.suffix cut).traceBefore gap = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro event seen
      obtain ⟨index, _, fired⟩ := Cfsm.Execution.mem_traceBefore_iff.mp seen
      have none := (Cfsm.Execution.stopped_after stopped (cut + index) (Nat.le_add_right _ _)).1
      change ordered.events (cut + index) = some event at fired
      rw [none] at fired
      cases fired
    simp [empty]
  exact ⟨time, stateEq.symm.trans (Cfsm.Execution.stopped_after stopped time followsCut).2,
    fun role => (sameTraces role).symm.trans (congrArg (Async.endpointTrace role) unchanged)⟩

/-- A live execution of a replacement in a recursion-free characteristic
tester yields a refining pair of maximal paths. The hole's path and the
tester's contact path may order independent actions differently. -/
theorem finite_characteristic_refinement_of_live [DecidableEq Label]
    {tester : L} {run : Exec} {hole : Fin n}
    (finite : tester.recursionFree) (distinct : peersDistinct hole tester)
    (peers : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : (run.states 0).queues = Cfsm.emptyQueues)
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (holeValid : ((run.states 0).endpoints hole).guarded ∧ ((run.states 0).endpoints hole).distinctLabels ∧
      peersDistinct hole ((run.states 0).endpoints hole))
    (fair : run.Fair)
    (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ (ordered : Exec) (cut : Nat) (tested : List (LocalAction (Fin n) Label SortName)),
      ordered.states 0 = run.states 0 ∧ Async.Reschedules ordered run ∧
        Follows Local.observes ((run.states 0).endpoints hole)
          (Path.prepend (Async.endpointTrace hole (ordered.traceBefore cut)) .end) ∧
        Follows Local.observes tester (Path.prepend (tested.map LocalAction.toAsyncAction) .end) ∧
        Refines (Path.prepend (Async.endpointTrace hole (ordered.traceBefore cut)) .end)
          (Path.prepend (tested.map LocalAction.toAsyncAction) .end) := by
  obtain ⟨ordered, cut, tested, begins, reordered, _, ended, testerRun, matched⟩ :=
    finite_characteristic_match_of_live finite distinct peers empty unique holeValid fair live
  have performed := Async.Configuration.endpoint_run (ordered.traceBefore_runs cut) hole
  rw [begins] at performed
  exact ⟨ordered, cut, tested, begins, reordered, follows_of_closed_run performed ended,
    follows_of_tester_run testerRun, matched.refines_of_complete⟩

end Mpst.Scoped.Global
