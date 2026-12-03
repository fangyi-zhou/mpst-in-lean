import Mpst.Process.AsyncCharacteristicFailure

namespace Mpst.Process.Async

open Scoped (Local Global)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName

open Scoped.Local.Async

local notation "Act" => Action (Fin n) Label SortName
local notation "Linear" => Path Act

private theorem characteristic_run_of_follow_trace {trace : List Act} {source target : L}
    (walk : FollowTrace Local.observes trace source target) :
    Run Global.localStep (trace.map Global.LocalAction.ofAsyncAction) source target := by
  induction walk with
  | empty => exact .empty
  | cons move _ ih => exact .cons (Local.observes_step_iff.mp move) ih

private theorem toAsyncAction_map {trace : List Act} :
    (trace.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction = trace := by
  induction trace with
  | nil => rfl
  | cons action rest ih => exact congrArg (action :: ·) ih

private theorem exposes_end_of_follows_end {type : L} (done : Follows Local.observes type .end) :
    Local.Exposes type .end := by
  rcases (Follows.eq_1 _ _ _).mp done with ⟨_, head⟩ | ⟨_, _, impossible, _⟩
  · obtain ⟨visible, exposed, view⟩ := head
    cases visible <;> first | exact exposed | cases view
  · cases impossible

private theorem completed_path {source cut : L} {trace : List Act}
    (walk : FollowTrace Local.observes trace source cut) (ended : Local.Exposes cut .end) :
    Follows Local.observes source (Path.prepend trace .end) :=
  walk.prepend_path ((Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, .end, ended, rfl⟩))

private theorem finite_receive_path_avoids_send {trace : List Act}
    (inputs : ∀ action ∈ trace, action.direction = .receive) :
    ¬ (Path.prepend trace .end).Occurs (fun action => action.direction = .send) := by
  intro occurs
  rcases Path.occurs_prepend.mp occurs with ⟨action, member, sends⟩ | ⟨_, _, impossible, _⟩
  · rw [inputs action member] at sends
    cases sends
  · cases impossible

private theorem passive_of_unique_receive_path [DecidableEq Label] {candidate : L} {trace : List Act}
    (guarded : candidate.guarded) (distinct : candidate.distinctLabels)
    (unique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend trace .end)
    (inputs : ∀ action ∈ trace, action.direction = .receive) :
    candidate.AllGuards (fun guard => guard.1 = .receive) := by
  apply allGuards_of_maximal_paths guarded distinct
  intro path follows index action atIndex
  cases direction : action.direction with
  | receive => rfl
  | send =>
    have absent := finite_receive_path_avoids_send inputs
    exact (absent ⟨index, action, unique path follows ▸ atIndex, direction⟩).elim

private theorem exists_linear_receive_tester [DecidableEq Label] {hole : Fin n} {source : L} {trace : List Act}
    (atPeers : Global.peersDistinct hole source)
    (follows : Follows Local.observes source (Path.prepend trace .end))
    (inputs : ∀ action ∈ trace, action.direction = .receive) :
    ∃ tester : L, (tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester) ∧
      Follows Local.observes tester (Path.prepend trace .end) ∧ Local.SyncSubtype source tester := by
  induction trace generalizing source with
  | nil =>
    have visible : Local.observes (Scoped.Term.end : L) .end := ⟨_, .end, rfl⟩
    have origin := (exposes_end_of_follows_end follows)
    refine ⟨.end, ⟨rfl, rfl, trivial⟩, ?_, ?_⟩
    · exact (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, visible⟩)
    · exact (Local.SyncSub.eq_1 _ _ _ _).mpr ⟨.end, .end, ⟨_, origin, rfl⟩, visible, .end⟩
  | cons action rest ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨impossible, _⟩ | ⟨first, next, head, step, tail⟩
    · cases impossible
    have same : first = action := Option.some.inj head.symm
    subst first
    have receive := inputs action List.mem_cons_self
    obtain ⟨direction, peer, label, sorts⟩ := action
    change direction = .receive at receive
    subst direction
    obtain ⟨different, nextPeers⟩ := Global.peersDistinct_step atPeers (Local.observes_step_iff.mp step)
    obtain ⟨tester, valid, continues, refines⟩ :=
      ih nextPeers tail (fun action member => inputs action (List.mem_cons_of_mem _ member))
    let testerAlt : Scoped.Local.Alternative Label SortName L := ⟨label, sorts, tester⟩
    let input : L := .branch (.receive, peer) label sorts tester .nil
    have visible : Local.observes input (.choice .receive peer testerAlt []) :=
      ⟨_, .branch, rfl⟩
    have followsInput : Follows Local.observes input (Path.cons ⟨.receive, peer, label, sorts⟩ (Path.prepend rest .end)) :=
      (Follows.eq_1 _ _ _).mpr (.inr ⟨_, tester, rfl, ⟨_, visible, .choose List.mem_cons_self⟩, continues⟩)
    have validInput : input.guarded ∧ input.distinctLabels ∧ Global.peersDistinct hole input := by
      refine ⟨?_, ?_, different, valid.2.2, trivial⟩
      · simpa [input, Scoped.Term.guarded, Scoped.Term.guardedFrom, Scoped.Branches.guardedContinuations] using valid.1
      · simpa [input, Scoped.Term.distinctLabels, Scoped.Branches.distinctAlternatives, Scoped.Branches.labels] using valid.2.1
    refine ⟨input, validInput, followsInput, ?_⟩
    obtain ⟨_, sourceView, moved⟩ := step
    cases moved with
    | choose member =>
      apply (Local.SyncSub.eq_1 _ _ _ _).mpr
      refine ⟨_, _, sourceView, visible, .receive ?_⟩
      intro offered available
      obtain rfl := List.mem_singleton.mp available
      exact ⟨⟨label, sorts, next⟩, member, rfl, rfl, refines⟩

private theorem maximal_matched_local_run (source : L) (tested : List Act) :
    ∃ (done pending : List Act) (cut : L), FollowTrace Local.observes done source cut ∧
      Refinement.MatchesPrefix done tested pending ∧
      ¬ ∃ (action : Act) (next : L) (skipped later : List Act),
        Scoped.Local.ObservedStep Local.observes action.direction action.peer action.label action.sorts cut next ∧
        pending = skipped ++ action :: later ∧ ∀ prior ∈ skipped, action.CanOvertake prior := by
  classical
  by_cases advances : ∃ (action : Act) (next : L) (skipped later : List Act),
      Scoped.Local.ObservedStep Local.observes action.direction action.peer action.label action.sorts source next ∧
      tested = skipped ++ action :: later ∧ ∀ prior ∈ skipped, action.CanOvertake prior
  · obtain ⟨action, next, skipped, later, step, rfl, canCross⟩ := advances
    obtain ⟨done, pending, cut, walk, matched, blocked⟩ := maximal_matched_local_run next (skipped ++ later)
    exact ⟨action :: done, pending, cut, .cons step walk, .advance action skipped later canCross matched, blocked⟩
  · exact ⟨[], tested, source, .empty, .empty _, advances⟩
termination_by tested.length
decreasing_by simp_wf; simp_all [List.length_append]

private theorem passive_head_after_walk [DecidableEq Label]
    {source cut : L} {trace : List Act} (walk : FollowTrace Local.observes trace source cut)
    (guarded : source.guarded) (distinct : source.distinctLabels)
    (passive : source.AllGuards (fun guard => guard.1 = .receive)) :
    Local.Exposes cut .end ∨ ∃ peer, Local.Ready cut .receive peer := by
  obtain ⟨invariant, initial, progress⟩ := Local.validated_observations guarded distinct
  have stays {start letNext : L} {steps : List Act}
      (path : FollowTrace Local.observes steps start letNext) (valid : invariant start)
      (passive : start.AllGuards (fun guard => guard.1 = .receive)) :
      invariant letNext ∧ letNext.AllGuards (fun guard => guard.1 = .receive) := by
    induction path with
    | empty => exact ⟨valid, passive⟩
    | cons observed _ ih =>
      have keeps := (Local.observes_step_iff.mp observed).allGuards passive
      obtain ⟨head, visible, _, children⟩ := progress _ valid
      obtain ⟨_, observed, move⟩ := observed
      rw [Local.observes_functional observed visible] at move
      cases move with
      | choose member => exact ih (children _ member) keeps.2
  obtain ⟨active, stillPassive⟩ := stays walk initial passive
  obtain ⟨head, observed, _, _⟩ := progress cut active
  cases head with
  | «end» =>
    exact .inl (exposes_end_of_follows_end ((Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, observed⟩)))
  | choice direction peer first rest =>
    have moves := Local.observes_step_iff.mp ⟨_, observed, Local.Head.Step.choose List.mem_cons_self⟩
    have receives := (moves.allGuards stillPassive).1
    exact .inr ⟨peer, first.label, first.sorts, first.next, receives ▸ moves⟩

/-- A finite input tester that no complete run of a passive candidate
matches gives a typed replacement with a reachable communication error.
The candidate can branch and may have recursive input continuations. -/
theorem exists_error_replacement_of_unmatched_finite_tester [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected tester : L} {tested : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (refines : Sync.Refines expected tester)
    (passive : candidate.AllGuards (fun guard => guard.1 = .receive))
    (testerPath : Follows Local.observes tester (Path.prepend tested .end))
    (testerInputs : ∀ action ∈ tested, action.direction = .receive)
    (noComplete : ∀ {done : List Act} {cut : L}, FollowTrace Local.observes done candidate cut →
      Local.Exposes cut .end → ¬ Refinement.MatchesPrefix done tested []) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨testerNext, testWalk, testEnd⟩ := Follows.split_prefix testerPath
  have testRun := characteristic_run_of_follow_trace testWalk
  have endedTester := exposes_end_of_follows_end testEnd
  obtain ⟨done, pending, cut, ownWalk, matched, blocked⟩ := maximal_matched_local_run candidate tested
  have ownRun := characteristic_run_of_follow_trace ownWalk
  have deferred : ∀ action ∈ pending, action.direction = .receive :=
    fun action present => testerInputs action ((matched.mem_tested action).mpr (.inr present))
  have prefixMatch : Refinement.MatchesPrefix
      ((done.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction)
      ((tested.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction) pending := by
    simpa only [toAsyncAction_map] using matched
  rcases passive_head_after_walk ownWalk candidateValid.1 candidateValid.2.1 passive with
      ended | ⟨peer, label, sorts, residual, ready⟩
  · have leftover : pending ≠ [] := fun same => noComplete ownWalk ended (same ▸ matched)
    exact exists_error_replacement_of_terminal_left_ended value testerValid expectedValid refines
      testRun ownRun prefixMatch ended (.inl leftover)
  · let action : Act := ⟨.receive, peer, label, sorts⟩
    have unavailable : ¬ ∃ skipped later, pending = skipped ++ action :: later ∧
        ∀ prior ∈ skipped, action.CanOvertake prior := by
      rintro ⟨skipped, later, shape, legal⟩
      exact blocked ⟨action, residual, skipped, later, Local.observes_step_iff.mpr ready, shape, legal⟩
    rcases Refinement.receive_obstruction rfl deferred unavailable with
      absent | ⟨skipped, wrong, later, shape, otherPeers, onPeer, _⟩
    · exact exists_error_replacement_of_terminal_right_ended_with_inputs value testerValid expectedValid refines
        candidateValid.2.2 testRun ownRun prefixMatch deferred (direction := .receive) (peer := peer)
        (label := label) (sorts := sorts)
        (fun prior member => ⟨deferred prior member, Ne.symm (absent prior member)⟩) endedTester ready
    · have wrongInput := deferred wrong (shape.symm ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨wrongDir, wrongPeer, wrongLabel, wrongSorts⟩ := wrong
      change wrongPeer = peer at onPeer
      change wrongDir = .receive at wrongInput
      subst wrongDir
      subst wrongPeer
      have refuses (next : L) : ¬ Local.Step .receive peer wrongLabel wrongSorts cut next := by
        intro accepts
        refine blocked ⟨⟨.receive, peer, wrongLabel, wrongSorts⟩, next, skipped, later,
          Local.observes_step_iff.mpr accepts, shape, ?_⟩
        intro prior member
        exact ⟨deferred prior (shape.symm ▸ List.mem_append_left _ member), Ne.symm (otherPeers prior member)⟩
      exact exists_error_replacement_of_input_mismatch_before_output value testerValid expectedValid refines
        candidateValid.2.2 testRun ownRun (shape ▸ prefixMatch)
        (fun prior member => deferred prior (shape.symm ▸ List.mem_append_left _ member))
        otherPeers ⟨label, sorts, residual, ready⟩ refuses

/-- Every failed SISO refinement between finite receive-only paths has a
characteristic error witness when the candidate has a unique maximal path. -/
theorem exists_error_replacement_of_finite_receive_paths [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected tester : L} {performed tested : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (refines : Sync.Refines expected tester)
    (_candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (testerPath : Follows Local.observes tester (Path.prepend tested .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
    (testerInputs : ∀ action ∈ tested, action.direction = .receive)
    (failed : ¬ Refines (Path.prepend performed .end) (Path.prepend tested .end)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  apply exists_error_replacement_of_unmatched_finite_tester value candidateValid expectedValid testerValid refines
    (passive_of_unique_receive_path candidateValid.1 candidateValid.2.1 candidateUnique candidateInputs) testerPath testerInputs
  intro _ _ walk ended matched
  exact failed (candidateUnique _ (completed_path walk ended) ▸ matched.refines_of_complete)

/-- Asynchronous subtyping is exactly fair-liveness replacement for a
passive candidate and an expected endpoint whose maximal paths are all
finite and receive-only. The candidate can branch or recurse. -/
theorem passive_preciseness_of_finite_receive_paths [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (passive : candidate.AllGuards (fun guard => guard.1 = .receive))
    (expectedPaths : ∀ path : Linear, Follows Local.observes expected path →
      ∃ tested : List Act, path = Path.prepend tested .end ∧ ∀ action ∈ tested, action.direction = .receive) :
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  constructor
  · intro subtype context _ queues
    exact liveReplacementAt_of_async_subtype subtype candidateValid.1 candidateValid.2.1
  · intro preserves
    apply Classical.byContradiction
    intro notSubtype
    obtain ⟨output, prunedOutput, input, prunedInput, rejects⟩ := AsyncSub.not_iff.mp notSubtype
    obtain ⟨expectedLinear, expectedFollows⟩ := input.exists_path
    have follows := prunedInput.source_path expectedFollows
    obtain ⟨tested, same, testerInputs⟩ := expectedPaths expectedLinear follows
    subst expectedLinear
    obtain ⟨tester, testerValid, testerPath, refines⟩ :=
      exists_linear_receive_tester expectedValid.2.2 follows testerInputs
    have noComplete {done : List Act} {cut : L} (walk : FollowTrace Local.observes done candidate cut)
        (ended : Local.Exposes cut .end) (matched : Refinement.MatchesPrefix done tested []) : False := by
      have inputs : ∀ action ∈ done, action.direction = .receive :=
        fun action member => testerInputs action ((matched.mem_tested action).mpr (.inl member))
      have kept := prunedOutput.retained_path Local.observes_functional (completed_path walk ended)
        (finite_receive_path_avoids_send inputs)
      exact rejects _ _ kept expectedFollows matched.refines_of_complete
    obtain ⟨context, program, atHole, accepts, typed, reachable⟩ :=
      exists_error_replacement_of_unmatched_finite_tester value candidateValid expectedValid testerValid
        (.inr ⟨refines, Local.Unambiguous.of_validated expectedValid.1 expectedValid.2.1⟩)
        passive testerPath testerInputs noComplete
    exact (preserves context atHole Cfsm.emptyQueues).safeReplacementAt (atHole.symm ▸ candidateValid.2.2) accepts program typed reachable

/-- The finite receive-only case with a unique maximal candidate path. -/
theorem finite_receive_preciseness [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L} {performed : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (_candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
    (expectedPaths : ∀ path : Linear, Follows Local.observes expected path →
      ∃ tested : List Act, path = Path.prepend tested .end ∧ ∀ action ∈ tested, action.direction = .receive) :
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected :=
  passive_preciseness_of_finite_receive_paths value candidateValid expectedValid
    (passive_of_unique_receive_path candidateValid.1 candidateValid.2.1 candidateUnique candidateInputs)
    expectedPaths

end Mpst.Process.Async
