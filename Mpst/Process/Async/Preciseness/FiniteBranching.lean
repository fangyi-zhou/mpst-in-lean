import Mpst.Process.Async.Preciseness.Characteristic
import Mpst.Process.Async.Pruning.BoundedOutputPruning
import Mpst.Scoped.Characteristic.Replay.ContactMatching

namespace Mpst.Process.Async

open Scoped (Global Local)
open Scoped.Local.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "ProcStep" => Configuration.step (n := n) (Label := Label) (Value := Value)
local notation "TypeStep" => Scoped.Async.Configuration.step (n := n) (Label := Label) (SortName := SortName)

private theorem traceBefore_erases {run : Cfsm.Execution ProcStep} {erased : Cfsm.Execution TypeStep}
    (events : ∀ time, erased.events time = (run.events time).map Event.erase) (time : Nat) :
    erased.traceBefore time = (run.traceBefore time).map Event.erase := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [Cfsm.Execution.traceBefore_succ, Cfsm.Execution.traceBefore_succ, List.map_append, ih, events time]
    cases run.events time <;> rfl

private theorem endpoint_run_of_erased_trace {before after : Configuration n Label Value}
    {events : List (Event n Label Value)} (run : Run Configuration.step events before after) (role : Fin n) :
    ∃ trace : List (LocalAction (Fin n) Label Value),
      trace.map LocalAction.toAsyncAction = Scoped.Async.endpointTrace role (events.map Event.erase) ∧
      Run LocalAction.processStep trace (before.programs role) (after.programs role) := by
  induction run with
  | empty => exact ⟨[], rfl, .empty⟩
  | @cons event first middle last rest move _ ih =>
    obtain ⟨trace, erases, acts⟩ := ih
    have subjectEq : event.erase.subject = event.subject := rfl
    by_cases active : event.subject = role
    · subst role
      refine ⟨(event.direction, Scoped.Async.peer event.erase, event.message) :: trace, ?_, .cons move.1 acts⟩
      simp only [List.map_cons, Scoped.Async.endpointTrace,
        List.filterMap_cons, subjectEq, ite_true, erases]
      rfl
    · exact ⟨trace, by simpa only [List.map_cons, Scoped.Async.endpointTrace, List.filterMap_cons,
        subjectEq, ite_eq_right active] using erases, (move.2.1 role (Ne.symm active)) ▸ acts⟩

private theorem finite_tester_length {source target : L} {trace : List (Global.LocalAction (Fin n) Label SortName)}
    (run : Run Global.localStep trace source target) (finite : source.recursionFree) :
    trace.length ≤ sizeOf source := by
  induction run with
  | empty => simp
  | cons move _ ih =>
    obtain ⟨next, smaller⟩ := Local.Step.finite_continuation move finite
    have bound := ih next
    simp only [List.length_cons]
    omega

private theorem complete_match_length {Role : Type}
    {performed tested pending : List (Scoped.Local.Async.Action Role Label SortName)}
    (matched : Refinement.MatchesPrefix performed tested pending) :
    performed.length + pending.length = tested.length := by
  induction matched with
  | empty => simp
  | advance _ _ _ _ _ ih =>
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

/-- Asynchronous subtyping is exactly fair FIFO liveness under replacement
against a recursion-free expected endpoint. The candidate may branch and recurse. -/
theorem preciseness_of_recursion_free_expected [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (finite : expected.recursionFree) :
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  constructor
  · intro subtype context _ queues
    exact liveReplacementAt_of_async_subtype subtype candidateValid.1 candidateValid.2.1
  · intro preserves
    apply Classical.byContradiction
    intro notSubtype
    obtain ⟨output, outputPruning, input, inputPruning, rejects⟩ := AsyncSub.not_iff.mp notSubtype
    obtain ⟨tester, finiteTester, testedValid, refines, bisimilar⟩ :=
      exists_finite_characteristic_tester finite expectedValid inputPruning
    obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testedValid.2.2
    obtain ⟨endpoints, _, projected, aligned⟩ :=
      Global.characteristic_configuration encoded testedValid.1 testedValid.2.1
    let context : Sync.Context n Label Value := ⟨hole, fun role _ => characteristic value (endpoints role)⟩
    have accepts : Accepts context Cfsm.emptyQueues expected :=
      characteristic_fifo_accepts value encoded testedValid.1 testedValid.2.1 testedValid.2.2
        expectedValid refines projected aligned
    obtain ⟨program, programTyped, policy⟩ := exists_typed_following_pruning value outputPruning (sizeOf tester)
    let network : Configuration n Label Value := ⟨context.plug program, Cfsm.emptyQueues⟩
    let types : Types := replaceEndpoint (.initial endpoints) hole candidate
    have networkTyped : network.Implements types := by
      refine ⟨?_, fun _ => rfl⟩
      intro role
      by_cases atHole : role = hole
      · subst role
        simpa [network, types, context, Sync.Context.plug, replaceEndpoint] using programTyped
      · simpa [network, types, context, Sync.Context.plug, replaceEndpoint, Scoped.Async.Configuration.initial, atHole]
          using characteristic_typed value (endpoints role)
    have live : ProcessLive network := preserves context rfl Cfsm.emptyQueues accepts program programTyped
    obtain ⟨run, begins, fair⟩ := Configuration.exists_fair network
    obtain ⟨erased, initial, events, implements⟩ :=
      Configuration.execution_preservation run (begins.symm ▸ networkTyped)
    have erasedFair := Configuration.erased_fair fair events implements
    have erasedLive := erased_execution_live (live run begins fair) events implements
    have testing : Global.CharacteristicPeers hole tester (erased.states 0).endpoints := by
      intro role other
      simpa [initial, types, replaceEndpoint, Scoped.Async.Configuration.initial, other] using projected role
    have unique (role : Fin n) (other : role ≠ hole) : Local.Unambiguous ((erased.states 0).endpoints role) := by
      obtain ⟨guarded, labels, _⟩ :=
        Global.characteristicEndpoint_valid testedValid.1 testedValid.2.1 testedValid.2.2 (testing role other)
      exact Local.Unambiguous.of_validated guarded labels
    have atHole : (erased.states 0).endpoints hole = candidate := by simp [initial, types, replaceEndpoint]
    have empty : (erased.states 0).queues = Cfsm.emptyQueues := by rw [initial]; rfl
    obtain ⟨ordered, cut, tested, _, reschedules, stopped, stoppedHole, testedRun, matched⟩ :=
      Global.finite_characteristic_match_of_live finiteTester testedValid.2.2 testing empty unique
        (atHole.symm ▸ candidateValid) erasedFair erasedLive
    obtain ⟨time, ends, traces⟩ := reschedules.replay_stopped_prefix stopped
    obtain ⟨trace, erasedTrace, processRun⟩ := endpoint_run_of_erased_trace (run.traceBefore_runs time) hole
    have sameTrace := erasedTrace.trans ((traceBefore_erases events time).symm ▸ traces hole)
    have starts : (run.states 0).programs hole = program := by
      simp [begins, network, context, Sync.Context.plug]
    have typedAtEnd := (implements time).1 hole
    have observesEnd : Local.observes ((erased.states time).endpoints hole) .end := ends.symm ▸ stoppedHole
    obtain ⟨visible, exposed, view⟩ := observesEnd
    have endpointEnded : Local.Exposes ((erased.states time).endpoints hole) .end := by
      cases visible <;> first | exact exposed | cases view
    have terminated := typedAtEnd.terminates endpointEnded
    have matchLength := complete_match_length matched
    have bounded : trace.length ≤ sizeOf tester := by
      simp only [List.length_nil, Nat.add_zero, List.length_map] at matchLength
      rw [← List.length_map LocalAction.toAsyncAction, sameTrace, matchLength]
      exact finite_tester_length testedRun finiteTester
    have followsOutput := policy.follows_of_run (starts ▸ processRun) bounded terminated
    rw [sameTrace] at followsOutput
    have followsInput : Follows Scoped.Local.Async.Tree.observes input
        (Path.prepend (tested.map Global.LocalAction.toAsyncAction) .end) :=
      (Global.follows_of_tester_run testedRun).of_bisimilar Local.observes_functional bisimilar.symm
    exact rejects _ _ followsOutput followsInput matched.refines_of_complete

end Mpst.Process.Async
