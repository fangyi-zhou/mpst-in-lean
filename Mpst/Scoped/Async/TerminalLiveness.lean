import Mpst.Scoped.Async.Execution.Trace
import Mpst.Scoped.Syntax.LocalPeers
import Mpst.Scoped.Subtyping.SyncRefutation
import Mpst.Theory.Fifo.LivenessTransfer

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Types" => Configuration n Label SortName
local notation "L" => Endpoint n Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))

private abbrev Waiting (state : Configuration n Label SortName) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

private theorem ended_stays {run : Exec} {role : Fin n}
    (ended : Local.observes ((run.states 0).endpoints role) .end) (time : Nat) :
    Local.observes ((run.states time).endpoints role) .end := by
  have stays {before after : L} {trace : List Act}
      (walk : Run (fun action => Local.Step action.direction action.peer action.label action.sorts) trace before after)
      (observedEnd : Local.observes before .end) : Local.observes after .end := by
    cases walk with
    | empty => exact observedEnd
    | cons step _ =>
      obtain ⟨_, visible, moved⟩ := Local.observes_step_iff.mpr step
      rw [Local.observes_functional visible observedEnd] at moved
      cases moved
  exact stays (Configuration.endpoint_run (run.traceBefore_runs time) role) ended

/-- Reachable states of a validated endpoint still expose a head and use
only peers distinct from that endpoint's role. -/
theorem observed_after_run [DecidableEq Label] {before after : L} {role : Fin n} {trace : List Act}
    (run : Run (fun action => Local.Step action.direction action.peer action.label action.sorts) trace before after)
    (guarded : before.guarded) (unique : before.distinctLabels) (peers : Global.peersDistinct role before) :
    (∃ head, Local.observes after head) ∧ Global.peersDistinct role after := by
  obtain ⟨invariant, initial, progress⟩ := Local.validated_observations guarded unique
  have stays {start finish : L} {actions : List Act}
      (walk : Run (fun action => Local.Step action.direction action.peer action.label action.sorts) actions start finish)
      (valid : invariant start) (peers : Global.peersDistinct role start) :
      invariant finish ∧ Global.peersDistinct role finish := by
    induction walk with
    | empty => exact ⟨valid, peers⟩
    | cons step _ ih =>
      have nextPeers := (Global.peersDistinct_step peers step).2
      obtain ⟨_, observed, _, residuals⟩ := progress _ valid
      obtain ⟨_, actual, move⟩ := Local.observes_step_iff.mpr step
      rw [Local.observes_functional actual observed] at move
      cases move with
      | choose present => exact ih (residuals _ present) nextPeers
  obtain ⟨valid, nextPeers⟩ := stays run initial peers
  obtain ⟨head, visible, _, _⟩ := progress after valid
  exact ⟨⟨head, visible⟩, nextPeers⟩

/-- In a live FIFO execution with terminated peers, the hole finishes
after consuming its remaining messages. There are no further events
and all queues are empty at the final cut. -/
theorem Configuration.live_hole_finishes_of_ended_peers {run : Exec} {hole : Fin n} [DecidableEq Label]
    {before : Types} {prior : List Fifo}
    (prefixRun : Run Configuration.step prior before (run.states 0))
    (live : run.Live Configuration.queues Waiting)
    (ended : ∀ role, role ≠ hole → Local.observes ((run.states 0).endpoints role) .end)
    (valid : (before.endpoints hole).guarded ∧ (before.endpoints hole).distinctLabels ∧
      Global.peersDistinct hole (before.endpoints hole)) :
    ∃ cut, (∀ role, Local.observes ((run.states cut).endpoints role) .end) ∧
      (run.states cut).queues = Cfsm.emptyQueues ∧ run.events cut = none ∧
      ∀ time event, run.events time = some event → event.subject = hole := by
  have onlyHole (time : Nat) (event : Fifo) (fires : run.events time = some event) : event.subject = hole := by
    apply Classical.byContradiction
    intro outside
    have step := (Cfsm.Execution.event_step fires).1
    obtain ⟨_, visible, moved⟩ := Local.observes_step_iff.mpr step
    rw [Local.observes_functional visible (ended_stays (ended event.subject outside) time)] at moved
    cases moved
  have emptyToPeers (time : Nat) (channel : Cfsm.Channel n) (outside : channel.receiver ≠ hole) :
      (run.states time).queues channel = [] := by
    cases contents : (run.states time).queues channel with
    | nil => rfl
    | cons message tail =>
      obtain ⟨later, _, fires⟩ := live.1 time channel message tail contents
      exact (outside (onlyHole later _ fires)).elim
  have receivesOnly (time : Nat) (event : Fifo) (fires : run.events time = some event) :
      event.direction = .receive := by
    cases direction : event.direction
    · have sender : event.channel.sender = hole := by
        simpa only [Cfsm.Event.subject, direction] using onlyHole time event fires
      have outside : event.channel.receiver ≠ hole :=
        fun same => event.channel.distinct (sender.trans same.symm)
      have added := (Cfsm.Execution.event_step fires).2.2.1
      rw [direction, emptyToPeers (time + 1) event.channel outside] at added
      simp at added
    · rfl
  have noSends (channel : Cfsm.Channel n) (start length : Nat) :
      Cfsm.channelMessages .send channel ((run.suffix start).traceBefore length) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro message found
    obtain ⟨event, inTrace, recorded⟩ := List.mem_filterMap.mp found
    obtain ⟨time, _, fires⟩ := Cfsm.Execution.mem_traceBefore_iff.mp inTrace
    simp [receivesOnly (start + time) event fires] at recorded
  have drained (channel : Cfsm.Channel n) : ∃ time, (run.states time).queues channel = [] := by
    obtain ⟨time, delivered⟩ := Cfsm.Execution.Drains.initial_queue_prefix
      (run := run) live.1 (fun move => move.2.2) channel
    have balance := Configuration.queue_balance (run.traceBefore_runs time) channel
    have none : Cfsm.channelMessages .send channel (run.traceBefore time) = [] := by
      simpa [Cfsm.Execution.traceBefore, Cfsm.Execution.suffix, Nat.zero_add] using noSends channel 0 time
    rw [none, List.append_nil] at balance
    have counts := delivered.length_le
    rw [balance, List.length_append] at counts
    exact ⟨time, List.eq_nil_of_length_eq_zero (by omega)⟩
  have staysEmpty {first later : Nat} (before : first ≤ later) (channel : Cfsm.Channel n)
      (empty : (run.states first).queues channel = []) : (run.states later).queues channel = [] := by
    obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le before
    have balance := Configuration.queue_balance ((run.suffix first).traceBefore_runs gap) channel
    change (run.states first).queues channel ++ _ = _ ++ (run.states (first + gap)).queues channel at balance
    rw [empty, noSends, List.nil_append] at balance
    exact (List.append_eq_nil_iff.mp balance.symm).2
  classical
  have byRole (role : Fin n) : ∃ time, ∀ channel : Cfsm.Channel n, channel.sender = role →
      channel.receiver = hole → (run.states time).queues channel = [] := by
    by_cases same : role = hole
    · exact ⟨0, fun channel sender receiver => (channel.distinct (sender.trans (same.trans receiver.symm))).elim⟩
    · let key : Cfsm.Channel n := ⟨role, hole, same⟩
      obtain ⟨time, exhausted⟩ := drained key
      refine ⟨time, fun channel sender receiver => ?_⟩
      have channelEq : channel = key := by
        cases channel with
        | mk actual recipient disjoint => cases sender; cases receiver; rfl
      exact channelEq.symm ▸ exhausted
  let timeOf (role : Fin n) := (byRole role).choose
  let times := (List.finRange n).map timeOf
  let cut := times.foldr max 0
  have bounded (values : List Nat) (time : Nat) (inList : time ∈ values) : time ≤ values.foldr max 0 := by
    induction values with
    | nil => exact (List.not_mem_nil inList).elim
    | cons head rest ih =>
      rcases List.mem_cons.mp inList with rfl | later
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)
  have allEmpty : (run.states cut).queues = Cfsm.emptyQueues := by
    funext channel
    by_cases receives : channel.receiver = hole
    · exact staysEmpty (bounded times _ (List.mem_map_of_mem (List.mem_finRange channel.sender))) channel
        ((byRole channel.sender).choose_spec channel rfl receives)
    · exact emptyToPeers cut channel receives
  have stopped : run.events cut = none := by
    cases fires : run.events cut with
    | none => rfl
    | some event =>
      have reads := (Cfsm.Execution.event_step fires).2.2.1
      rw [receivesOnly cut event fires, allEmpty] at reads
      cases reads
  refine ⟨cut, ?_, allEmpty, stopped, onlyHole⟩
  intro role
  by_cases same : role = hole
  · subst role
    obtain ⟨⟨head, observed⟩, separate⟩ :=
      observed_after_run (Configuration.endpoint_run (prefixRun.append (run.traceBefore_runs cut)) hole)
        valid.1 valid.2.1 valid.2.2
    cases head with
    | «end» => exact observed
    | choice direction peer first rest =>
      have move : Local.Step direction peer first.label first.sorts ((run.states cut).endpoints hole) first.next :=
        Local.observes_step_iff.mp ⟨_, observed, .choose List.mem_cons_self⟩
      have distinct := (Global.peersDistinct_step separate move).1
      cases direction with
      | send =>
        let event : Fifo := ⟨.send, ⟨hole, peer, distinct⟩, (first.label, first.sorts)⟩
        obtain ⟨after, allowed⟩ := Configuration.enabled_of_endpoint_step (event := event) move
          (fun impossible => nomatch impossible)
        have stuck := run.follows cut
        rw [stopped] at stuck
        exact (stuck.2 event after allowed).elim
      | receive =>
        let channel : Cfsm.Channel n := ⟨peer, hole, distinct.symm⟩
        obtain ⟨later, order, _, fires⟩ := live.2 cut channel ⟨_, _, _, move⟩
        have none := (Cfsm.Execution.stopped_after stopped later order).1
        rw [none] at fires
        cases fires
  · exact ended_stays (ended role same) cut

/-- The termination and drainage result for peers at a syntactic end. -/
theorem Configuration.live_hole_finishes {run : Exec} {hole : Fin n} [DecidableEq Label]
    {before : Types} {prior : List Fifo}
    (prefixRun : Run Configuration.step prior before (run.states 0))
    (live : run.Live Configuration.queues Waiting)
    (ended : ∀ role, role ≠ hole → (run.states 0).endpoints role = .end)
    (valid : (before.endpoints hole).guarded ∧ (before.endpoints hole).distinctLabels ∧
      Global.peersDistinct hole (before.endpoints hole)) :
    ∃ cut, (∀ role, Local.observes ((run.states cut).endpoints role) .end) ∧
      (run.states cut).queues = Cfsm.emptyQueues ∧ run.events cut = none ∧
      ∀ time event, run.events time = some event → event.subject = hole :=
  live_hole_finishes_of_ended_peers prefixRun live
    (fun role outside => ended role outside ▸ ⟨_, .end, rfl⟩) valid

end Mpst.Scoped.Async
