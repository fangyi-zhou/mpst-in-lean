import Mpst.Scoped.Characteristic.Replay.ContactMatching
import Mpst.Scoped.Characteristic.Replay.Infinite

namespace Mpst.Scoped.Global

open Scoped.Local.Async (Action Follows Path Refines)

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))

private theorem prepend_agrees {A : Type} (prefixActions : List A) (left right : Path A)
    {index : Nat} (earlier : index < prefixActions.length) :
    (Path.prepend prefixActions left).atIndex index = (Path.prepend prefixActions right).atIndex index := by
  induction prefixActions generalizing index with
  | nil => simp at earlier
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih (Nat.lt_of_succ_lt_succ earlier)

private theorem contactPath_eq_of_infinite_rounds {hole : Fin n} {tester : L} {run ordered : Exec}
    (prefixes : Nat → CharacteristicPrefix hole tester run)
    (initial : (prefixes 0).tested = [])
    (progress : ∀ i, ∃ action, (prefixes i).Extends (prefixes (i + 1)) action)
    (traces : ∀ i, ordered.traceBefore (prefixes i).cut =
      (prefixes i).ordered.traceBefore (prefixes i).cut)
    {path : Path Act}
    (tested : ∀ i, ∃ tail, path = Path.prepend ((prefixes i).tested.map LocalAction.toAsyncAction) tail) :
    contactPath ordered hole 0 = path := by
  have length (i : Nat) : (prefixes i).tested.length = i := by
    induction i with
    | zero => simp [initial]
    | succ i ih =>
      obtain ⟨_, extension⟩ := progress i
      simp [extension.adds, ih]
  apply Path.ext
  funext index
  obtain ⟨tail, pathEq⟩ := tested (index + 1)
  let cursor := prefixes (index + 1)
  rw [contactPath_prepend_traceBefore ordered hole cursor.cut, traces (index + 1), cursor.contacts, pathEq]
  apply prepend_agrees
  rw [List.length_map]
  change index < (prefixes (index + 1)).tested.length
  rw [length]
  exact Nat.lt_succ_self _

/-- A live replacement in a characteristic tester yields maximal hole
and tester paths related by asynchronous SISO refinement. The tester
may unfold recursive binders and may take a finite or infinite path. -/
theorem characteristic_refinement_of_live [DecidableEq Label] {tester : L} {run : Exec} {hole : Fin n}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ peersDistinct hole tester)
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : (run.states 0).queues = Cfsm.emptyQueues)
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (holeValid : ((run.states 0).endpoints hole).guarded ∧ ((run.states 0).endpoints hole).distinctLabels ∧
      peersDistinct hole ((run.states 0).endpoints hole))
    (fair : run.Fair)
    (live : run.Live Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender)) :
    ∃ tested, Follows Local.observes tester tested ∧
      Follows Local.observes ((run.states 0).endpoints hole) (Async.endpointPath run hole 0) ∧
      Refines (Async.endpointPath run hole 0) tested := by
  classical
  have allUnique (role : Fin n) : Local.Unambiguous ((run.states 0).endpoints role) := by
    by_cases atHole : role = hole
    · subst role
      exact Local.Unambiguous.of_validated holeValid.1 holeValid.2.1
    · exact unique role atHole
  have semValid time := Async.observed_after_run (Async.Configuration.endpoint_run (run.traceBefore_runs time) hole)
    holeValid.1 holeValid.2.1 holeValid.2.2
  have holeFollows := Async.endpointPath_follows_of_live run hole fair live
    (fun t => (semValid t).1) (fun t => (semValid t).2) 0
  obtain ⟨prefixes, _, _, tested0, residual0, rounds⟩ :=
    exists_characteristic_contact_prefixes_prioritizing_hole testerValid.1 testerValid.2.1 testerValid.2.2
      projected (fun channel _ _ => congrFun empty channel) allUnique fair live
  by_cases terminal : ∃ i, Local.observes (prefixes i).residual .end
  · obtain ⟨index, ended⟩ := terminal
    let cursor := prefixes index
    have endedPeers (role : Fin n) (outside : role ≠ hole) :
        Local.observes ((cursor.ordered.states cursor.cut).endpoints role) .end :=
      characteristicPeer_end_head ended (by
        simpa only [characteristicEndpoint, ite_eq_right outside] using cursor.projected role outside)
    obtain ⟨offset, _, drained, stopped, onlyHole⟩ :=
      Async.Configuration.live_hole_finishes_of_ended_peers
        (cursor.ordered.traceBefore_runs cursor.cut) ((cursor.reschedules.live live).suffix cursor.cut)
        endedPeers (cursor.starts.symm ▸ holeValid)
    let endTime := cursor.cut + offset
    have drainsAtEnd : (cursor.ordered.states endTime).queues = Cfsm.emptyQueues := drained
    have stopsAtEnd : cursor.ordered.events endTime = none := stopped
    have traceContact : contactTrace hole (cursor.ordered.traceBefore endTime) = cursor.tested := by
      have noContacts : contactTrace hole ((cursor.ordered.suffix cursor.cut).traceBefore offset) = [] := by
        apply contactTrace_of_hole_actions
        intro event member
        obtain ⟨time, _, fired⟩ := Cfsm.Execution.mem_traceBefore_iff.mp member
        exact onlyHole time event fired
      rw [Cfsm.Execution.traceBefore_add cursor.ordered cursor.cut offset]
      unfold contactTrace at noContacts ⊢
      rw [List.filterMap_append, noContacts, List.append_nil]
      exact cursor.contacts
    have fifo := Async.Configuration.queue_run (cursor.ordered.traceBefore_runs endTime)
    rw [cursor.starts, empty, drainsAtEnd] at fifo
    have matched := matches_contacts_of_drained hole _ fifo
    rw [traceContact] at matched
    have holeEnds : Async.endpointPath cursor.ordered hole endTime = .end := by
      apply Path.eq_end
      apply Async.endpointPath_ended_iff.mpr
      apply (Cfsm.Execution.nextSelected_none_iff _ _ _).mpr
      intro later order event fired _
      have idle := (Cfsm.Execution.stopped_after stopsAtEnd later order).1
      rw [idle] at fired
      cases fired
    refine ⟨Path.prepend (cursor.tested.map LocalAction.toAsyncAction) .end,
      follows_of_tester_run_to_end cursor.path ended, holeFollows, ?_⟩
    rw [← cursor.reschedules.endpointPath_eq hole,
      Async.endpointPath_prepend_traceBefore cursor.ordered hole endTime, holeEnds]
    exact matched.refines_of_complete
  · have progresses i := (rounds i).resolve_left (fun ended => terminal ⟨i, ended.1⟩)
    have completeRounds i : ∃ action, (prefixes i).Extends (prefixes (i + 1)) action := by
      obtain ⟨action, extension, _⟩ := progresses i
      exact ⟨action, extension⟩
    obtain ⟨ordered, starts, total, fits, paths, draining⟩ :=
      CharacteristicPrefix.exists_infinite_execution prefixes progresses allUnique live
    obtain ⟨tested, follows, common⟩ := CharacteristicPrefix.exists_contact_path prefixes tested0
      (fun i => .inr (completeRounds i))
    have contacts := contactPath_eq_of_infinite_rounds prefixes tested0 completeRounds (fun i => (fits i).1) common
    let queues := ordered.toQueueExecution Async.Configuration.queues (fun moved => moved.2.2) total
    have queueStarts : queues.states 0 = Cfsm.emptyQueues := by
      change (ordered.states 0).queues = _
      rw [starts, empty]
    have matched := refines_contactPath_of_draining queues hole queueStarts (show queues.Drains id from draining)
    have holeSame : queues.projectedPath (fun event => event.subject = hole) Async.endpointAction 0 =
        Async.endpointPath ordered hole 0 :=
      Cfsm.Execution.projectedPath_eq_of_events (fun _ => rfl) _ _ _
    have contactSame : contactPath queues hole 0 = contactPath ordered hole 0 :=
      Cfsm.Execution.projectedPath_eq_of_events (fun _ => rfl) _ _ _
    rw [holeSame, paths hole, contactSame, contacts] at matched
    exact ⟨tested, residual0 ▸ follows, holeFollows, matched⟩

end Mpst.Scoped.Global
