import Mpst.Process.Async.Preciseness.Replay

namespace Mpst.Process.Async

open Scoped (Local Global)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName

private theorem no_pending_inputs_from {peer : Fin n}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (avoids : ∀ action ∈ pending, action.peer ≠ peer) :
    Scoped.Async.endpointMessages .receive peer pending = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro signature present
  obtain ⟨action, member, kept⟩ := List.mem_filterMap.mp present
  simp [avoids action member] at kept

/-- A tester continuation that omits a direction on a channel cannot
supply its dual. After deferring pending inputs, the candidate either
sends an orphan or awaits a message that cannot arrive. -/
theorem exists_error_replacement_of_omitted_action [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive)
    (notQueued : direction = .receive → ∀ action ∈ pending, action.peer ≠ peer)
    (absent : testerNext.AllGuards (· ≠ (direction, peer)))
    (ready : Local.Ready candidateNext direction peer) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨fifo, after, reached, atCut, peers, queues⟩ :=
    Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected testRun ownRun matched deferred
  obtain ⟨label, sorts, next, step⟩ := ready
  have distinct := (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) step).1
  have placed := peers peer distinct.symm
  simp only [Global.characteristicEndpoint, ite_eq_right distinct.symm] at placed
  have peerAbsent := Global.characteristicPeer_avoids distinct.symm direction placed
    (peers_distinct_after_local_run testRun testerValid.2.2) absent
  cases direction with
  | send =>
    let channel : Cfsm.Channel n := ⟨hole, peer, distinct⟩
    let event : Fifo := ⟨.send, channel, (label, sorts)⟩
    obtain ⟨next, moved⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := event)
      (atCut.symm ▸ step : Local.Step .send peer label sorts (after.endpoints hole) next)
      (fun impossible => nomatch impossible)
    have sent : next.queues channel = after.queues channel ++ [(label, sorts)] := moved.2.2.1
    have idle := moved.2.1 peer distinct.symm
    refine ⟨fifo ++ [event], next, reached.append (.cons moved .empty), .orphan channel ?_ ?_⟩
    · rw [sent]
      simp
    · change ¬ TypeMayAct (next.endpoints peer) .receive hole
      rw [idle]
      exact TypeMayAct.not_of_allGuards peerAbsent
  | receive =>
    let channel : Cfsm.Channel n := ⟨peer, hole, distinct.symm⟩
    refine ⟨fifo, after, reached, .starvation channel ⟨label, sorts, next, atCut.symm ▸ step⟩ ?_ ?_⟩
    · have shape := queues channel
      simpa [channel, no_pending_inputs_from (notQueued rfl)] using shape
    · exact TypeMayAct.not_of_allGuards peerAbsent

/-- An exhausted tester with only deferred inputs left distinguishes
a candidate that tries an action beyond the matched tester trace. -/
theorem exists_error_replacement_of_terminal_right_ended_with_inputs [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext residual : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive)
    (legal : ∀ action ∈ pending,
      (⟨direction, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake action)
    (finished : Local.Exposes testerNext .end)
    (ready : Local.Step direction peer label sorts candidateNext residual) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  refine exists_error_replacement_of_omitted_action value testerValid expectedValid refines candidatePeers
    testRun ownRun matched deferred ?_
    (TypeMayAct.allGuards_of_not (TypeMayAct.not_of_exposes_end finished direction peer)) ⟨label, sorts, residual, ready⟩
  rintro rfl action present
  exact Ne.symm (legal action present).2

/-- An infinite sequence of inputs from other peers gives a starvation
witness when the tester continuation has that single maximal path. -/
theorem exists_error_replacement_of_absent_input_path [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n}
    {tester testerNext expected candidate candidateNext residual : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {path : Scoped.Local.Async.Path (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (guarded : testerNext.guarded) (distinct : testerNext.distinctLabels)
    (unique : ∀ other, Scoped.Local.Async.Follows Local.observes testerNext other → other = path)
    (absent : ∀ index, ∃ prior,
      (Scoped.Local.Async.Path.prepend pending path).atIndex index = some prior ∧
        (⟨.receive, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake prior)
    (ready : Local.Step .receive peer label sorts candidateNext residual) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  open Scoped.Local.Async in
  have seenOnlyOtherInputs (action : Action (Fin n) Label SortName)
      (seen : (Path.prepend pending path).Occurs (· = action)) :
      action.direction = .receive ∧ peer ≠ action.peer := by
    obtain ⟨index, _, selected, rfl⟩ := seen
    obtain ⟨prior, atIndex, legal⟩ := absent index
    obtain rfl := Option.some.inj (selected.symm.trans atIndex)
    exact legal
  have deferred (action : Scoped.Local.Async.Action (Fin n) Label SortName) (present : action ∈ pending) :=
    seenOnlyOtherInputs action (Scoped.Local.Async.Path.occurs_prepend.mpr (.inl ⟨action, present, rfl⟩))
  refine exists_error_replacement_of_omitted_action value testerValid expectedValid refines candidatePeers
    testRun ownRun matched (fun action member => (deferred action member).1)
    (fun _ action member => Ne.symm (deferred action member).2) ?_ ⟨label, sorts, residual, ready⟩
  apply Scoped.Local.Async.allGuards_of_maximal_paths guarded distinct
  intro other follows index action atIndex same
  rw [unique other follows] at atIndex
  have observed := seenOnlyOtherInputs action
    (Scoped.Local.Async.Path.occurs_prepend.mpr (.inr ⟨index, action, atIndex, rfl⟩))
  exact observed.2 (congrArg Prod.snd same).symm

private theorem first_output (trace : List (Scoped.Local.Async.Action (Fin n) Label SortName)) :
    (∀ action ∈ trace, action.direction = .receive) ∨
      ∃ inputs output remaining, trace = inputs ++ output :: remaining ∧ output.direction = .send ∧
        ∀ action ∈ inputs, action.direction = .receive := by
  induction trace with
  | nil => exact .inl (fun _ present => (List.not_mem_nil present).elim)
  | cons head rest ih =>
    cases direction : head.direction with
    | send => exact .inr ⟨[], head, rest, rfl, direction, fun _ present => (List.not_mem_nil present).elim⟩
    | receive =>
      rcases ih with onlyInputs | ⟨before, output, remaining, rfl, sends, onlyInputs⟩
      · exact .inl (fun action present => (List.mem_cons.mp present).elim
          (fun same => same.symm ▸ direction) (onlyInputs action))
      · refine .inr ⟨head :: before, output, remaining, rfl, sends, ?_⟩
        intro action present
        rcases List.mem_cons.mp present with rfl | later
        · exact direction
        · exact onlyInputs action later

/-- An incompatible pending tester input is at the head of its channel
once the peers have run up to the first pending output. The messages
from any earlier inputs on other channels stay queued. -/
theorem exists_error_replacement_of_input_mismatch_before_output [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {skipped later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (skipped ++ ⟨.receive, awaited, label, sorts⟩ :: later))
    (inputs : ∀ action ∈ skipped, action.direction = .receive)
    (otherPeers : ∀ action ∈ skipped, action.peer ≠ awaited)
    (waiting : Local.Ready candidateNext .receive awaited)
    (refused : ∀ next, ¬ Local.Step .receive awaited label sorts candidateNext next) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  have distinct : hole ≠ awaited := by
    obtain ⟨_, _, _, step⟩ := waiting
    exact (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) step).1
  let channel : Cfsm.Channel n := ⟨awaited, hole, distinct.symm⟩
  let incompatible : Scoped.Local.Async.Action (Fin n) Label SortName := ⟨.receive, awaited, label, sorts⟩
  have inputPrefix (more : List (Scoped.Local.Async.Action (Fin n) Label SortName))
      (allInputs : ∀ action ∈ more, action.direction = .receive) :
      ∀ action ∈ skipped ++ incompatible :: more, action.direction = .receive := by
    intro action appears
    rcases List.mem_append.mp appears with earlier | following
    · exact inputs action earlier
    · rcases List.mem_cons.mp following with rfl | later
      · rfl
      · exact allInputs action later
  have arrives : ∃ (fifo : List Fifo) (state : Types) (tail : List (Label × List SortName)),
      Run Scoped.Async.Configuration.step fifo (.initial endpoints) state ∧
      state.endpoints hole = candidateNext ∧ state.queues channel = (label, sorts) :: tail := by
    have queueHead (more : List (Scoped.Local.Async.Action (Fin n) Label SortName)) :
        Scoped.Async.endpointMessages .receive awaited (skipped ++ incompatible :: more) =
          (label, sorts) :: Scoped.Async.endpointMessages .receive awaited more := by
      have omitted := no_pending_inputs_from otherPeers
      unfold Scoped.Async.endpointMessages at omitted ⊢
      rw [List.filterMap_append, omitted]
      simp [incompatible]
    rcases first_output later with allInputs | ⟨more, output, remaining, length, sends, allInputs⟩
    · obtain ⟨fifo, state, reached, atCut, _, queued⟩ :=
        Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected
          testRun ownRun matched (inputPrefix later allInputs)
      refine ⟨fifo, state, Scoped.Async.endpointMessages .receive awaited later, reached, atCut, ?_⟩
      simpa only [queued channel, channel, ite_true, eq_self] using queueHead later
    · have newMatch : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
          (tested.map Global.LocalAction.toAsyncAction) ((skipped ++ incompatible :: more) ++ output :: remaining) := by
        simpa only [List.append_assoc, List.cons_append, ← length, incompatible] using matched
      obtain ⟨fifo, state, _, _, reached, atCut, _, _, _, queued⟩ :=
        Global.characteristic_fifo_before_pending_output testerValid.2.2 candidatePeers atHole projected
          testRun ownRun newMatch (inputPrefix more allInputs) sends
      refine ⟨fifo, state, Scoped.Async.endpointMessages .receive awaited more, reached, atCut, ?_⟩
      have available := queued channel (.inl distinct.symm)
      simpa only [available, channel, ite_true, eq_self] using queueHead more
  obtain ⟨fifo, state, tail, reached, atCut, queued⟩ := arrives
  exact ⟨fifo, state, reached, .mismatch channel label sorts tail queued
    (show Local.Ready (state.endpoints hole) .receive awaited from atCut.symm ▸ waiting)
    (show ∀ next, ¬ Local.Step .receive awaited label sorts (state.endpoints hole) next from atCut.symm ▸ refused)⟩

/-- A deferred tester input with an incompatible signature reaches the
head of the candidate's awaited channel. Earlier inputs can remain
queued from other peers. -/
theorem exists_error_replacement_of_deferred_input_mismatch [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {skipped later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (skipped ++ ⟨.receive, awaited, label, sorts⟩ :: later))
    (inputs : ∀ action ∈ skipped ++ later, action.direction = .receive)
    (otherPeers : ∀ action ∈ skipped, action.peer ≠ awaited)
    (waiting : Local.Ready candidateNext .receive awaited)
    (refused : ∀ next, ¬ Local.Step .receive awaited label sorts candidateNext next) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_of_input_mismatch_before_output value testerValid expectedValid refines candidatePeers
    testRun ownRun matched (fun action present => inputs action (List.mem_append_left _ present))
    otherPeers waiting refused

/-- Pending inputs from other peers can be deferred through a matched
prefix until the tester awaits an output. If the candidate is waiting
for an input, that state is a deadlock. -/
theorem exists_error_replacement_of_input_output_barrier [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole active awaited : Fin n}
    {tester testerNext expected candidate candidateNext next : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (deferred : ∀ action ∈ pending, action.direction = .receive ∧ action.peer ≠ awaited)
    (output : Local.Step .send active label sorts testerNext next)
    (input : Local.Ready candidateNext .receive awaited) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, after, ran, actual, peers, queues⟩ :=
    Global.characteristic_fifo_defer_pending_inputs testerValid.2.2 atHole projected testRun ownRun matched
      (fun action member => (deferred action member).1)
  have different : hole ≠ active :=
    (Global.peersDistinct_step (peers_distinct_after_local_run testRun testerValid.2.2) output).1
  refine ⟨trace, after, ran, characteristic_deadlock_input_output actual peers different output input ?_ ?_⟩
  · intro channel outside
    simp [queues, outside]
  · intro channel atCandidate sender
    simp only [queues, atCandidate, ite_true, sender]
    exact no_pending_inputs_from (fun action member => (deferred action member).2)

/-- The first unmatched tester output blocks the relay when the
candidate awaits an input with no queued message. Already anticipated
outputs are queued on channels outside the awaited relay channels. -/
theorem exists_error_replacement_of_pending_output_deadlock [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole active awaited : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending later : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    {label : Label} {sorts : List SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidateValid : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) (pending ++ ⟨.send, active, label, sorts⟩ :: later))
    (deferred : ∀ action ∈ pending, action.direction = .receive ∧ action.peer ≠ awaited)
    (input : Local.Ready candidateNext .receive awaited) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, state, boundary, _, ran, reachedHole, reachedPeers, output, distinct, queueShape⟩ :=
    Global.characteristic_fifo_before_pending_output testerValid.2.2 candidateValid atHole projected
      testRun ownRun matched (fun action member => (deferred action member).1) rfl
  refine ⟨trace, state, ran,
    characteristic_deadlock_with_pending_sends reachedHole reachedPeers distinct output input ?_ ?_⟩
  · intro channel receiver accessible
    simp only [queueShape channel accessible, ite_eq_right receiver]
  · intro channel receiver sender
    have outside : channel.sender ≠ hole := fun same => channel.distinct (same.trans receiver.symm)
    rw [queueShape channel (.inl outside), ite_eq_left receiver, sender]
    exact no_pending_inputs_from (fun action member => (deferred action member).2)

/-- A terminated replacement is distinguished after any matched prefix
with a pending tester action or a further tester round. -/
theorem exists_error_replacement_of_terminal_left_ended [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (finished : Local.Exposes candidateNext .end)
    (unfinished : pending ≠ [] ∨ ∃ direction peer, Local.Ready testerNext direction peer) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨_, remaining, cut, finalPeers, reached, atCut, queueRun, pendingOrder, lastPeers, peerRuns⟩ :=
    Global.characteristic_fifo_matched_cut testerValid.2.2 atHole projected testRun ownRun matched
  have stopped : Local.Exposes (cut.endpoints hole) .end := atCut.symm ▸ finished
  classical
  by_cases needed : ∃ event ∈ remaining, (event : Fifo).subject = hole
  · obtain ⟨trace, after, tries, fails⟩ := terminated_endpoint_error_of_peer_continuation stopped queueRun peerRuns needed
    exact ⟨_, after, reached.append tries, fails⟩
  · have noActions : Scoped.Async.endpointTrace hole remaining = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro action present
      obtain ⟨event, member, selected⟩ := List.mem_filterMap.mp present
      by_cases owner : event.subject = hole
      · exact needed ⟨event, member, owner⟩
      · simp [owner] at selected
    have ready : ∃ direction peer, Local.Ready testerNext direction peer := by
      rcases unfinished with missing | available
      · exact (missing (pendingOrder.symm.trans noActions)).elim
      · exact available
    let after (role : Fin n) := if role = hole then cut.endpoints hole else finalPeers role
    have stillAtHole : after hole = candidateNext := by simp [after, atCut]
    have stillPeers : Global.CharacteristicPeers hole testerNext after := by
      intro role outside
      simpa only [after, ite_eq_right outside] using lastPeers role outside
    have moves : Run Scoped.Async.Configuration.step remaining cut (.initial after) := by
      apply Scoped.Async.Configuration.run_of_endpoint_runs queueRun
      intro role
      by_cases owner : role = hole
      · subst role
        simpa [Scoped.Async.Configuration.initial, after, noActions] using
          (Run.empty : Run _ [] (cut.endpoints hole) (cut.endpoints hole))
      · simpa [Scoped.Async.Configuration.initial, after, owner] using peerRuns role owner
    obtain ⟨_, final, progresses, fails⟩ := characteristic_failure_candidate_ended stillAtHole stillPeers finished
      (peers_distinct_after_local_run testRun testerValid.2.2) ready
    exact ⟨_, final, reached.append (moves.append progresses), fails⟩

/-- If a candidate can send a sequence that the finite linear tester
cannot receive on a channel, its characteristic peers distinguish the
candidate by fair liveness. The original context starts with empty queues. -/
theorem exists_nonlive_replacement_from_characteristic_bad_send [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {expected candidate : L}
    {tested : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : (Global.linearEndpoint tested).guarded ∧ (Global.linearEndpoint tested).distinctLabels ∧
      Global.peersDistinct hole (Global.linearEndpoint tested))
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected (Global.linearEndpoint tested))
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole (Global.linearEndpoint tested) endpoints →
      ∃ (trace : List Fifo) (after : Types) (channel : Cfsm.Channel n), channel.sender = hole ∧
        Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧
        ¬ Cfsm.channelMessages .send channel trace <+:
          Scoped.Async.endpointMessages .send channel.receiver (tested.map Global.LocalAction.toAsyncAction)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testerValid.2.2
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Global.characteristic_configuration encoded testerValid.1 testerValid.2.1
  let original := replaceEndpoint (.initial endpoints) hole expected
  let replaced := replaceEndpoint original hole candidate
  have atHole : replaced.endpoints hole = candidate := by simp [replaced, replaceEndpoint]
  have peers : Global.CharacteristicPeers hole (Global.linearEndpoint tested) replaced.endpoints := by
    intro role outside
    simpa [replaced, original, replaceEndpoint, outside, Scoped.Async.Configuration.initial] using projected role
  obtain ⟨trace, after, channel, sends, run, outsidePrefix⟩ := fails replaced.endpoints atHole peers
  obtain ⟨valid, live⟩ := characteristic_fifo_environment encoded testerValid.1 testerValid.2.1 testerValid.2.2
    expectedValid refines projected aligned
  have empty : defaultQueues value original = Cfsm.emptyQueues := rfl
  have originalAtHole : original.endpoints hole = expected := by simp [original, replaceEndpoint]
  have undrained (continuation : Cfsm.Execution
      (Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)))
      (begins : continuation.states 0 = after) : ¬ continuation.Drains Scoped.Async.Configuration.queues := by
    refine Global.characteristic_fifo_no_draining_of_bad_send_prefix channel
      (sends.symm ▸ peers) (sends.symm ▸ distinct) run ?_ continuation begins
    simpa only [Scoped.Async.Configuration.initial, Cfsm.emptyQueues, List.nil_append] using outsidePrefix
  obtain ⟨context, program, atContext, accepted, typed, nonlive⟩ :=
    exists_nonlive_replacement_of_no_draining_extension value (original := original) valid live
      (fun _ _ => rfl) run (fun continuation begins _ => undrained continuation begins)
  rw [empty, originalAtHole] at accepted
  rw [empty] at nonlive
  exact ⟨context, program, atContext, accepted, typed, nonlive⟩

/-- A send that cannot be matched after a finite legal prefix gives a
fair-liveness failure with the characteristic peers of a linear tester. -/
theorem exists_nonlive_replacement_of_blocked_send_for_linear_test [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {expected candidate cut next : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {pending : List (Scoped.Local.Async.Action (Fin n) Label SortName)} {label : Label} {sorts : List SortName}
    (testerValid : (Global.linearEndpoint tested).guarded ∧ (Global.linearEndpoint tested).distinctLabels ∧
      Global.peersDistinct hole (Global.linearEndpoint tested))
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected (Global.linearEndpoint tested))
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (candidatePeers : Global.peersDistinct hole candidate) (ownRun : Run Global.localStep performed candidate cut)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) pending)
    (output : Local.Step .send peer label sorts cut next)
    (blocked : ¬ ∃ skipped later, pending = skipped ++ ⟨.send, peer, label, sorts⟩ :: later ∧
      ∀ prior ∈ skipped,
        (⟨.send, peer, label, sorts⟩ : Scoped.Local.Async.Action (Fin n) Label SortName).CanOvertake prior) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ ¬ ProcessLive ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_nonlive_replacement_from_characteristic_bad_send value testerValid expectedValid refines distinct
  intro endpoints atHole projected
  obtain ⟨trace, _, before, _, prefixRun, atCut, _, _, _, _, ownTrace⟩ :=
    Global.characteristic_fifo_matched_cut_with_trace testerValid.2.2 atHole projected
      (Global.linearEndpoint_run tested) ownRun matched
  have different := (Global.peersDistinct_step (peers_distinct_after_local_run ownRun candidatePeers) output).1
  let channel : Cfsm.Channel n := ⟨hole, peer, different⟩
  let emitted : Fifo := ⟨.send, channel, (label, sorts)⟩
  obtain ⟨after, step⟩ := Scoped.Async.Configuration.enabled_of_endpoint_step (event := emitted)
    (atCut.symm ▸ output : Local.Step .send peer label sorts (before.endpoints hole) next)
    (fun impossible => nomatch impossible)
  refine ⟨trace ++ [emitted], after, channel, rfl, prefixRun.append (.cons step .empty), ?_⟩
  have sentPrefix : Cfsm.channelMessages .send channel trace =
      Scoped.Async.endpointMessages .send peer (performed.map Global.LocalAction.toAsyncAction) := by
    have view : Scoped.Async.endpointMessages .send peer (Scoped.Async.endpointTrace hole trace) = _ :=
      Scoped.Async.endpointMessages_endpointTrace .send channel trace
    rw [← view, ownTrace]
  have extension : Cfsm.channelMessages .send channel (trace ++ [emitted]) =
      Scoped.Async.endpointMessages .send peer (performed.map Global.LocalAction.toAsyncAction) ++ [(label, sorts)] := by
    have split : Cfsm.channelMessages .send channel (trace ++ [emitted]) =
        Cfsm.channelMessages .send channel trace ++ Cfsm.channelMessages .send channel [emitted] :=
      List.filterMap_append
    rw [split, sentPrefix]
    simp [Cfsm.channelMessages, emitted]
  rw [extension]
  exact matched.send_not_prefix_of_blocked blocked

end Mpst.Process.Async
