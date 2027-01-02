import Mpst.Process.Async.Preciseness.Mismatch

namespace Mpst.Process.Async

open Scoped (Local Global)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Ends" => Scoped.Async.Endpoints n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Fifo" => Scoped.Async.FifoEvent n Label SortName

private theorem exists_error_replacement_from_characteristic_pruned_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester expected candidate : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ (trace : List Fifo) (after : Types) (policy : Ends),
        Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧
        (∀ role, policy role = after.endpoints role ∨ OutputPruning (after.endpoints role) (policy role)) ∧
        TypeError ⟨policy, after.queues⟩) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testerValid.2.2
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Global.characteristic_configuration encoded testerValid.1 testerValid.2.1
  let original := replaceEndpoint (.initial endpoints) hole expected
  let replaced := replaceEndpoint original hole candidate
  have atHole : replaced.endpoints hole = candidate := by simp [replaced, replaceEndpoint]
  have peers : Global.CharacteristicPeers hole tester replaced.endpoints := by
    intro role outside
    simpa [replaced, original, replaceEndpoint, outside, Scoped.Async.Configuration.initial] using projected role
  obtain ⟨trace, after, policy, run, pruned, failed⟩ := fails replaced.endpoints atHole peers
  obtain ⟨valid, live⟩ := characteristic_fifo_environment encoded testerValid.1 testerValid.2.1 testerValid.2.2
    expectedValid refines projected aligned
  obtain ⟨context, program, atContext, accepted, typed, reachesError⟩ :=
    exists_error_replacement_of_pruned_type_run value (hole := hole) (original := original) valid live
      (fun _ _ => rfl) run policy pruned failed
  have noQueues : defaultQueues value original = Cfsm.emptyQueues := rfl
  have originalAtHole : original.endpoints hole = expected := by simp [original, replaceEndpoint]
  rw [noQueues, originalAtHole] at accepted
  rw [noQueues] at reachesError
  exact ⟨context, program, atContext, accepted, typed, reachesError⟩

theorem exists_error_replacement_from_characteristic_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester expected candidate : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (fails : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_pruned_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, after, run, failed⟩ := fails endpoints atHole projected
  exact ⟨trace, after, after.endpoints, run, fun _ => .inl rfl, failed⟩

private theorem exists_error_replacement_after_characteristic_replay [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (replay : ∀ endpoints : Ends, endpoints hole = candidate →
      Global.CharacteristicPeers hole tester endpoints →
      ∃ (next : Ends) (fifo : List Fifo),
        next hole = candidateNext ∧ Global.CharacteristicPeers hole testerNext next ∧
        Run Scoped.Async.Configuration.step fifo (.initial endpoints) (.initial next))
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨boundary, _, atBoundary, boundaryPeers, prior⟩ := replay endpoints atHole projected
  obtain ⟨suffix, after, rest, failed⟩ := fails boundary atBoundary boundaryPeers
  exact ⟨_, after, prior.append rest, failed⟩

/-- A fully matched tester prefix can use anticipated actions. Any
error reachable from its completed round boundary distinguishes the
candidate in a context that accepts the expected type. -/
theorem exists_error_replacement_after_completed_match [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) [])
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected =>
      Global.characteristic_fifo_completed_match testerValid.2.2 atHole projected testRun ownRun matched) fails

/-- An error from a characteristic round boundary after a shared prefix
yields an erroneous typed replacement in a context that accepts the
original expected type. The tester may be an input pruning of that type. -/
theorem exists_error_replacement_after_characteristic_prefix [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep trace tester testerNext)
    (ownRun : Run Global.localStep trace candidate candidateNext)
    (fails : ∀ endpoints : Ends, endpoints hole = candidateNext →
      Global.CharacteristicPeers hole testerNext endpoints →
      ∃ suffix after, Run Scoped.Async.Configuration.step suffix (.initial endpoints) after ∧ TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected => Global.characteristic_fifo_prefix testerValid.2.2 atHole projected testRun ownRun) fails

theorem peers_distinct_after_local_run {hole : Fin n} {before after : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (moves : Run Global.localStep trace before after) (valid : Global.peersDistinct hole before) :
    Global.peersDistinct hole after := by
  induction moves with
  | empty => exact valid
  | cons front _ ih => exact ih (Global.peersDistinct_step valid front).2

private theorem termination_failure_at_boundary {hole : Fin n} {tester candidate : L} {endpoints : Ends}
    (atHole : endpoints hole = candidate) (projected : Global.CharacteristicPeers hole tester endpoints)
    (testerPeers : Global.peersDistinct hole tester) (candidatePeers : Global.peersDistinct hole candidate)
    (unequal : (Local.Exposes candidate .end ∧ ∃ direction peer, Local.Ready tester direction peer) ∨
      (Local.Exposes tester .end ∧ ∃ direction peer, Local.Ready candidate direction peer)) :
    ∃ trace after, Run Scoped.Async.Configuration.step trace (.initial endpoints) after ∧ TypeError after := by
  rcases unequal with ⟨done, active⟩ | ⟨done, active⟩
  · exact characteristic_failure_candidate_ended atHole projected done testerPeers active
  · exact characteristic_failure_tester_ended atHole projected done candidatePeers active

/-- Unequal termination after a complete finite block related by SISO
refinement has a distinguishing FIFO context. -/
theorem exists_error_replacement_of_termination_after_finite_refinement [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep performed candidate candidateNext)
    (related : Scoped.Local.Async.Refines
      (Scoped.Local.Async.Path.prepend (performed.map Global.LocalAction.toAsyncAction) .end)
      (Scoped.Local.Async.Path.prepend (tested.map Global.LocalAction.toAsyncAction) .end))
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_completed_match value testerValid expectedValid refines
    testRun ownRun related.matches_finite
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after a shared prefix has a distinguishing FIFO
context, in both directions. -/
theorem exists_error_replacement_of_termination_at_prefix [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (testRun : Run Global.localStep trace tester testerNext)
    (ownRun : Run Global.localStep trace candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_characteristic_prefix value testerValid expectedValid refines testRun ownRun
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after one legal SISO anticipation has a
distinguishing FIFO context. -/
theorem exists_error_replacement_of_termination_after_anticipation [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n} {direction : Direction}
    {tester testerNext expected candidate candidateNext : L} {label : Label} {sorts : List SortName}
    {skipped : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (canCross : ∀ action ∈ skipped, (Global.LocalAction.toAsyncAction (direction, peer, label, sorts)).CanOvertake
      action.toAsyncAction)
    (testRun : Run Global.localStep (skipped ++ [(direction, peer, label, sorts)]) tester testerNext)
    (ownRun : Run Global.localStep ((direction, peer, label, sorts) :: skipped) candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_after_characteristic_replay value testerValid expectedValid refines
    (fun _ atHole projected =>
      Global.characteristic_fifo_anticipation testerValid.2.2 atHole projected canCross testRun ownRun)
  intro endpoints atHole projected
  exact termination_failure_at_boundary atHole projected
    (peers_distinct_after_local_run testRun testerValid.2.2)
    (peers_distinct_after_local_run ownRun candidatePeers) unequal

/-- Unequal termination after one legally anticipated output has a
distinguishing FIFO context with the early send buffered across its prefix. -/
theorem exists_error_replacement_of_termination_after_anticipated_send [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole peer : Fin n}
    {tester testerNext expected candidate candidateNext : L} {label : Label} {sorts : List SortName}
    {skipped : List (Global.LocalAction (Fin n) Label SortName)}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester) (candidatePeers : Global.peersDistinct hole candidate)
    (canCross : ∀ action ∈ skipped, action.1 = .receive ∨ peer ≠ action.2.1)
    (testRun : Run Global.localStep (skipped ++ [(.send, peer, label, sorts)]) tester testerNext)
    (ownRun : Run Global.localStep ((.send, peer, label, sorts) :: skipped) candidate candidateNext)
    (unequal : (Local.Exposes candidateNext .end ∧ ∃ direction peer, Local.Ready testerNext direction peer) ∨
      (Local.Exposes testerNext .end ∧ ∃ direction peer, Local.Ready candidateNext direction peer)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ :=
  exists_error_replacement_of_termination_after_anticipation value testerValid expectedValid refines candidatePeers
    canCross testRun ownRun unequal

/-- If a replacement stops after anticipating an input, the first
overtaken input is an orphan. If the replacement instead waits on that
channel and refuses the queued signature, it is a head mismatch. -/
theorem exists_error_replacement_of_overtaken_input [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (refuses : Local.Exposes candidateNext .end ∨
      (Local.Ready candidateNext .receive prior.peer ∧
        ∀ next, ¬ Local.Step .receive prior.peer prior.label prior.sorts candidateNext next)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, cut, reached, atCut, channel, sender, receiver, tail, head⟩ :=
    Global.characteristic_fifo_overtaken_input_queued testerValid.2.2 atHole projected testRun ownRun
      matched reads legal
  refine ⟨trace, cut, reached, ?_⟩
  have same : cut.endpoints channel.receiver = candidateNext := receiver ▸ atCut
  rcases refuses with done | ⟨waiting, noStep⟩
  · refine .orphan channel (by rw [head]; exact List.cons_ne_nil _ _) ?_
    exact TypeMayAct.not_of_exposes_end (same.symm ▸ done) _ _
  · refine .mismatch channel prior.label prior.sorts tail head ?_ ?_
    · change Local.Ready (cut.endpoints channel.receiver) .receive channel.sender
      rwa [same, sender]
    · rwa [same, sender]

/-- An overtaken input becomes an orphan when the replacement implements
its continuation using an output pruning that omits that input channel. -/
theorem exists_error_replacement_of_lost_overtaken_input [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext policy : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (pruned : OutputPruning candidateNext policy)
    (omits : policy.AllGuards (· ≠ (.receive, prior.peer))) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_from_characteristic_pruned_run value testerValid expectedValid refines
  intro endpoints atHole projected
  obtain ⟨trace, cut, reached, atCut, channel, sender, receiver, tail, head⟩ :=
    Global.characteristic_fifo_overtaken_input_queued testerValid.2.2 atHole projected testRun ownRun
      matched reads legal
  let policies (role : Fin n) := if role = hole then policy else cut.endpoints role
  refine ⟨trace, cut, policies, reached, ?_, .orphan channel ?_ ?_⟩
  · intro role
    by_cases active : role = hole
    · subst role
      exact .inr (by simpa [policies, atCut] using pruned)
    · exact .inl (by simp [policies, active])
  · change cut.queues channel ≠ []
    rw [head]
    exact List.cons_ne_nil _ _
  · change ¬ TypeMayAct (policies channel.receiver) .receive channel.sender
    rw [receiver, sender]
    simpa [policies] using TypeMayAct.not_of_allGuards omits

/-- An unfolded output pruning that omits the overtaken channel gives
an actual well-typed process that leaves the input orphaned. -/
theorem exists_error_replacement_of_lost_input_in_pruning [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n}
    {tester testerNext expected candidate candidateNext : L}
    {tested performed : List (Global.LocalAction (Fin n) Label SortName)}
    {prior selected : Scoped.Local.Async.Action (Fin n) Label SortName} {skipped later : List _}
    {tree : Scoped.Local.Async.Tree (Fin n) Label SortName}
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tester)
    (testRun : Run Global.localStep tested tester testerNext)
    (ownRun : Run Global.localStep (performed ++ [Global.LocalAction.ofAsyncAction selected]) candidate candidateNext)
    (matched : Scoped.Local.Async.Refinement.MatchesPrefix (performed.map Global.LocalAction.toAsyncAction)
      (tested.map Global.LocalAction.toAsyncAction) ((prior :: skipped) ++ selected :: later))
    (reads : selected.direction = .receive)
    (legal : ∀ input ∈ prior :: skipped, selected.CanOvertake input)
    (pruned : Scoped.Local.Async.Prunes .send Local.observes candidateNext tree)
    (omits : tree.Avoids (fun direction peer => (direction, peer) = (.receive, prior.peer))) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨policy, selected, avoids⟩ := OutputPruning.exists_avoiding pruned omits
  exact exists_error_replacement_of_lost_overtaken_input value testerValid expectedValid refines
    testRun ownRun matched reads legal selected avoids

end Mpst.Process.Async
