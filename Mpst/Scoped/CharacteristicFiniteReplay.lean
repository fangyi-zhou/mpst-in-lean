import Mpst.Scoped.CharacteristicContactReplay
import Mpst.Scoped.RecursiveProjection
import Mpst.Scoped.AsyncTerminalLiveness

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "LocalAct" => LocalAction (Fin n) Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
private abbrev Waits (state : Async.Configuration n Label SortName) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

/-- Read peer contacts as actions of the tester at the hole. This omits
both the hole's own actions and the inter-peer relay traffic. -/
def contactTrace (hole : Fin n) (trace : List Fifo) : List LocalAct :=
  trace.filterMap fun event =>
    if Async.peer event = hole then
      some (opposite event.direction, event.subject, event.message.1, event.message.2)
    else none

private theorem contactTrace_avoids_hole {hole : Fin n} {trace : List Fifo}
    (away : ∀ event ∈ trace, Async.peer event ≠ hole) : contactTrace hole trace = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro action seen
  obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp seen
  simp [away event member] at selected

/-- The hole's own actions contribute no peer contacts. -/
theorem contactTrace_of_hole_actions {hole : Fin n} {trace : List Fifo}
    (holeActs : ∀ event ∈ trace, event.subject = hole) : contactTrace hole trace = [] := by
  apply contactTrace_avoids_hole
  intro event member isHole
  have subject := holeActs event member
  obtain ⟨direction, channel, message⟩ := event
  cases direction
  · exact channel.distinct (subject.trans isHole.symm)
  · exact channel.distinct (isHole.trans subject.symm)

private theorem contactTrace_relay {hole active : Fin n} (different : hole ≠ active) (label : Label) :
    contactTrace (SortName := SortName) hole
      (Async.rendezvousTrace ((relayRing hole active).map (relayMessage label))) = [] := by
  apply contactTrace_avoids_hole
  intro event member
  obtain ⟨message, found, included⟩ := List.mem_flatMap.mp member
  obtain ⟨channel, belongs, rfl⟩ := List.mem_map.mp found
  have avoids := relayRing_avoids different.symm belongs
  rcases List.mem_cons.mp included with rfl | last
  · exact avoids.2
  · obtain rfl := List.mem_singleton.mp last
    exact avoids.1

private theorem contactTrace_contact {hole active : Fin n} (different : hole ≠ active)
    (direction : Direction) (label : Label) (sorts : List SortName) :
    contactTrace hole [characteristicContact hole active different direction label sorts] =
      [(direction, active, label, sorts)] := by
  rw [contactTrace, List.filterMap_cons, characteristicContact_peer, ite_eq_left rfl]
  cases direction <;> rfl

/-- Normalize one completed tester round as an execution prefix. This
also applies when the selected branch is exposed by unfolding recursion. -/
theorem characteristic_contact_prefix {tester : L} {run : Exec} {hole active : Fin n}
    {direction : Direction} {first : Local.Alternative Label SortName L}
    {rest : List (Local.Alternative Label SortName L)}
    (distinct : peersDistinct hole tester)
    (observed : Local.observes tester (.choice direction active first rest))
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues Waits) :
    ∃ (ordered : Exec) (cut : Nat) (next : L) (label : Label) (sorts : List SortName),
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
      cut > 0 ∧ (ordered.traceBefore cut).length = cut ∧
      Local.Step direction active label sorts tester next ∧
      contactTrace hole (ordered.traceBefore cut) = [(direction, active, label, sorts)] ∧
      CharacteristicPeers hole next (ordered.states cut).endpoints ∧
      (∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
        (ordered.states cut).queues channel = []) ∧
      (∀ role, role ≠ hole → ∃ event ∈ ordered.traceBefore cut, event.subject = role) := by
  have firstStep : Local.Step direction active first.label first.sorts tester first.next :=
    Local.observes_step_iff.mp ⟨_, observed, .choose (by cases first; exact List.mem_cons_self)⟩
  have different := (peersDistinct_step distinct firstStep).1
  obtain ⟨ordered, next, time, label, sorts, starts, orderedFair, reorders, step, onlyHole,
    orderedTrace, length, atEnd, _, _, innerEmpty⟩ :=
    fair_characteristic_contact_round different observed projected empty unique fair live
  let relay := Async.rendezvousTrace ((relayRing hole active).map (relayMessage (SortName := SortName) label))
  let cut := time + 1 + relay.length
  refine ⟨ordered, cut, next, label, sorts, starts, orderedFair, reorders, by omega,
    length, step, ?_, atEnd, innerEmpty, ?_⟩
  · rw [orderedTrace]
    simp only [contactTrace, List.filterMap_append]
    change contactTrace hole (run.traceBefore time) ++
      contactTrace hole [characteristicContact hole active different direction label sorts] ++
      contactTrace hole relay = _
    rw [contactTrace_of_hole_actions onlyHole, contactTrace_contact, contactTrace_relay different]
    rfl
  · intro role outside
    rw [orderedTrace]
    by_cases activeRole : role = active
    · subst role
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), characteristicContact_subject⟩
    · obtain ⟨channel, visits, arrives⟩ := relayRing_visits outside activeRole
      let message := relayMessage (SortName := SortName) label channel
      have onRing : message ∈ (relayRing hole active).map (relayMessage (SortName := SortName) label) :=
        List.mem_map_of_mem visits
      let event : Fifo := (⟨.receive, message⟩ : Async.Event (Fin n) Label SortName).toCfsm
      refine ⟨event, List.mem_append_right _ ?_, arrives⟩
      exact List.mem_flatMap.mpr ⟨message, onRing, by simp [event]⟩

/-- In a live replacement execution, all characteristic peers of a
recursion-free tester follow one complete path of that tester. The
order of their contacts with the hole records the selected branches. -/
theorem finite_characteristic_contacts (tester : L) {run : Exec} {hole : Fin n}
    (finite : tester.recursionFree) (distinct : peersDistinct hole tester)
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues Waits) :
    ∃ (ordered : Exec) (cut : Nat) (tested : List LocalAct),
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
        ordered.Live Async.Configuration.queues Waits ∧ (ordered.traceBefore cut).length = cut ∧
        contactTrace hole (ordered.traceBefore cut) = tested ∧ Run localStep tested tester .end ∧
        (∀ role, role ≠ hole → (ordered.states cut).endpoints role = .end) ∧
        ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
          (ordered.states cut).queues channel = [] := by
  cases shape : tester with
  | «end» =>
    refine ⟨run, 0, [], rfl, fair, Async.Reschedules.refl run, live, rfl, rfl, ?_, ?_, empty⟩
    · exact .empty
    · intro role outside
      have lookup := projected role outside
      simpa [shape, characteristicEndpoint, characteristicPeer, outside, eq_comm] using lookup
  | var index => exact index.elim0
  | mu body => simp [shape, Term.recursionFree] at finite
  | branch guard label sorts first rest =>
    obtain ⟨direction, active⟩ := guard
    have observed : Local.observes tester (.choice direction active ⟨label, sorts, first⟩ rest.alternatives) := by
      rw [shape]
      exact ⟨_, .branch, rfl⟩
    obtain ⟨front, stop, next, selected, payload, starts, frontFair, reorders, _, frontLength, step,
      frontContacts, atEnd, innerEmpty, _⟩ :=
      characteristic_contact_prefix distinct observed projected empty unique fair live
    have tailUnique (role : Fin n) (away : role ≠ hole) :
        Local.Unambiguous (((front.suffix stop).states 0).endpoints role) :=
      Async.Configuration.unambiguous_after_run (front.traceBefore_runs stop) role (starts.symm ▸ unique role away)
    obtain ⟨continues, smaller⟩ := step.finite_continuation finite
    obtain ⟨last, cut, tested, lastStarts, lastFair, lastSchedule, _, lastLength, lastContacts,
      walked, ended, emptyLast⟩ :=
      finite_characteristic_contacts next (run := front.suffix stop) continues (peersDistinct_step distinct step).2
        atEnd innerEmpty tailUnique (frontFair.suffix stop) ((reorders.live live).suffix stop)
    obtain ⟨ordered, begins, orderedFair, kept, suffix, schedule⟩ :=
      Async.reschedule_suffix lastSchedule lastStarts lastFair frontLength
    have completeSchedule := schedule.trans reorders
    have final : ordered.states (stop + cut) = last.states cut := congrArg (fun e : Exec => e.states cut) suffix
    have full : ordered.traceBefore (stop + cut) = front.traceBefore stop ++ last.traceBefore cut := by
      rw [Cfsm.Execution.traceBefore_add, kept, suffix]
    refine ⟨ordered, stop + cut, (direction, active, selected, payload) :: tested, begins.trans starts,
      orderedFair, completeSchedule, completeSchedule.live live, ?_, ?_, .cons (shape ▸ step) walked, ?_, ?_⟩
    · rw [full, List.length_append, frontLength, lastLength]
    · rw [full]
      change contactTrace hole (front.traceBefore stop ++ last.traceBefore cut) = _
      unfold contactTrace at frontContacts lastContacts ⊢
      rw [List.filterMap_append, frontContacts, lastContacts]
      rfl
    · exact final.symm ▸ ended
    · exact final.symm ▸ emptyLast
termination_by sizeOf tester
decreasing_by exact smaller

/-- A live replacement run for a recursion-free characteristic tester
reaches a fully drained, terminated network. The peer contacts up to that
cut record a complete tester path. -/
theorem finite_characteristic_execution [DecidableEq Label] {tester : L} {run : Exec} {hole : Fin n}
    (finite : tester.recursionFree) (distinct : peersDistinct hole tester)
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (holeValid : ((run.states 0).endpoints hole).guarded ∧ ((run.states 0).endpoints hole).distinctLabels ∧
      peersDistinct hole ((run.states 0).endpoints hole))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues Waits) :
    ∃ (ordered : Exec) (cut : Nat) (tested : List LocalAct),
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
        ordered.Live Async.Configuration.queues Waits ∧
        contactTrace hole (ordered.traceBefore cut) = tested ∧ Run localStep tested tester .end ∧
        (∀ role, Local.observes ((ordered.states cut).endpoints role) .end) ∧
        (ordered.states cut).queues = Cfsm.emptyQueues ∧ ordered.events cut = none := by
  obtain ⟨ordered, boundary, tested, starts, orderedFair, reorders, orderedLive, _, contacts, walked, peersEnd, _⟩ :=
    finite_characteristic_contacts tester finite distinct projected empty unique fair live
  obtain ⟨endIndex, allEnd, drained, stopped, onlyHole⟩ :=
    Async.Configuration.live_hole_finishes (ordered.traceBefore_runs boundary) (orderedLive.suffix boundary)
      peersEnd (starts.symm ▸ holeValid)
  refine ⟨ordered, boundary + endIndex, tested, starts, orderedFair, reorders, orderedLive, ?_,
    walked, allEnd, drained, stopped⟩
  have noPeerContacts : contactTrace hole ((ordered.suffix boundary).traceBefore endIndex) = [] := by
    apply contactTrace_of_hole_actions
    intro event member
    obtain ⟨time, _, fired⟩ := Cfsm.Execution.mem_traceBefore_iff.mp member
    exact onlyHole time event fired
  rw [Cfsm.Execution.traceBefore_add]
  have split : contactTrace hole (ordered.traceBefore boundary ++ (ordered.suffix boundary).traceBefore endIndex) =
      contactTrace hole (ordered.traceBefore boundary) ++ contactTrace hole ((ordered.suffix boundary).traceBefore endIndex) :=
    List.filterMap_append
  rw [split, contacts, noPeerContacts, List.append_nil]

end Mpst.Scoped.Global
