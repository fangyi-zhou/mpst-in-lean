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

private theorem unique_path_step_signature [DecidableEq Label] {type before after other : L}
    {done : List Act} {action alternate : Act}
    (guarded : type.guarded) (distinct : type.distinctLabels)
    (unique : ∀ (first last : Linear), Follows Local.observes type first → Follows Local.observes type last → first = last)
    (walk : FollowTrace Local.observes done type before)
    (step : Scoped.Local.ObservedStep Local.observes action.direction action.peer action.label action.sorts before after)
    (alternateStep : Scoped.Local.ObservedStep Local.observes alternate.direction alternate.peer alternate.label
      alternate.sorts before other) : action = alternate := by
  obtain ⟨invariant, root, observes⟩ := Local.validated_observations guarded distinct
  have advance {source target : L} {selected : Act} (active : invariant source)
      (move : Scoped.Local.ObservedStep Local.observes selected.direction selected.peer selected.label selected.sorts source target) :
      invariant target := by
    obtain ⟨head, observed, _, stays⟩ := observes source active
    obtain ⟨_, actual, transition⟩ := move
    rw [Local.observes_functional actual observed] at transition
    cases transition with
    | choose member => exact stays _ member
  have stays {source target : L} {trace : List Act}
      (prefixRun : FollowTrace Local.observes trace source target) (valid : invariant source) : invariant target := by
    induction prefixRun with
    | empty => exact valid
    | cons move _ ih => exact ih (advance valid move)
  have active := stays walk root
  have progress (current : L) (valid : invariant current) : ∃ head, Local.observes current head ∧
      ∀ alt ∈ head.alternatives, invariant alt.next := by
    obtain ⟨head, visible, _, continues⟩ := observes current valid
    exact ⟨head, visible, continues⟩
  have withStep {selected : Act} {next : L}
      (move : Scoped.Local.ObservedStep Local.observes selected.direction selected.peer selected.label selected.sorts before next) :
      ∃ tail, Follows Local.observes type (Path.prepend done (Path.cons selected tail)) := by
    obtain ⟨tail, follows⟩ := Follows.exists_of_progress progress (advance active move)
    exact ⟨tail, walk.prepend_path ((Follows.eq_1 _ _ _).mpr (.inr ⟨selected, next, rfl, move, follows⟩))⟩
  obtain ⟨first, firstPath⟩ := withStep step
  obtain ⟨last, lastPath⟩ := withStep alternateStep
  have same := unique _ _ firstPath lastPath
  have atBoundary (act : Act) (tail : Linear) (trace : List Act) :
      (Path.prepend trace (.cons act tail)).atIndex trace.length = some act := by
    induction trace with
    | nil => rfl
    | cons before rest ih => exact ih
  have heads := congrArg (fun path : Linear => path.atIndex done.length) same
  rw [atBoundary, atBoundary] at heads
  exact Option.some.inj heads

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

/-- Every failed SISO refinement between finite receive-only paths has a
characteristic error witness when the candidate has a unique maximal path. -/
theorem exists_error_replacement_of_finite_receive_paths [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected tester : L} {performed tested : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (refines : Sync.Refines expected tester)
    (candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (testerPath : Follows Local.observes tester (Path.prepend tested .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
    (testerInputs : ∀ action ∈ tested, action.direction = .receive)
    (failed : ¬ Refines (Path.prepend performed .end) (Path.prepend tested .end)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨expectedNext, testWalk, testEnd⟩ := Follows.split_prefix testerPath
  have testRun := characteristic_run_of_follow_trace testWalk
  have endedTester := exposes_end_of_follows_end testEnd
  obtain ⟨done, next, pending, split, matched, deferred, blocked⟩ :=
    passive_finite_refinement_failure candidateInputs testerInputs failed
  have follows : Follows Local.observes candidate (Path.prepend done (Path.prepend next .end)) := by
    rwa [← Path.prepend_append, ← split]
  obtain ⟨candidateNext, ownWalk, residualPath⟩ := Follows.split_prefix follows
  have ownRun := characteristic_run_of_follow_trace ownWalk
  have prefixMatch : Refinement.MatchesPrefix
      ((done.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction)
      ((tested.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction) pending := by
    simpa only [toAsyncAction_map] using matched
  rcases blocked with ⟨rfl, leftover⟩ | ⟨action, tail, rfl, receives, blocked⟩
  · exact exists_error_replacement_of_terminal_left_ended value testerValid expectedValid refines
      testRun ownRun prefixMatch (exposes_end_of_follows_end residualPath) (.inl leftover)
  · rcases (Follows.eq_1 _ _ _).mp residualPath with ⟨impossible, _⟩ | ⟨selected, residual, first, move, _⟩
    · cases impossible
    have same : selected = action := Option.some.inj first.symm
    subst selected
    obtain ⟨direction, peer, label, sorts⟩ := action
    change direction = .receive at receives
    subst direction
    have step : Local.Step .receive peer label sorts candidateNext residual := Local.observes_step_iff.mp move
    rcases blocked with absent | ⟨skipped, wrong, later, shape, otherPeers, onPeer, wrongSignature⟩
    · exact exists_error_replacement_of_terminal_right_ended_with_inputs value testerValid expectedValid
        refines candidateValid.2.2 testRun ownRun prefixMatch deferred
        (direction := .receive) (peer := peer) (label := label) (sorts := sorts)
        (fun prior member => ⟨deferred prior member, Ne.symm (absent prior member)⟩) endedTester step
    · have wrongInput := deferred wrong (shape.symm ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨wrongDir, wrongPeer, wrongLabel, wrongSorts⟩ := wrong
      change wrongDir = .receive at wrongInput
      change wrongPeer = peer at onPeer
      subst wrongDir
      subst wrongPeer
      have refuses (residual : L) : ¬ Local.Step .receive peer wrongLabel wrongSorts candidateNext residual := by
        intro accepts
        apply wrongSignature
        exact unique_path_step_signature candidateValid.1 candidateValid.2.1
          (fun first last left right => (candidateUnique first left).trans (candidateUnique last right).symm)
          ownWalk (Local.observes_step_iff.mpr accepts) move
      exact exists_error_replacement_of_input_mismatch_before_output value testerValid expectedValid refines
        candidateValid.2.2 testRun ownRun (shape ▸ prefixMatch)
        (fun prior member => deferred prior (shape.symm ▸ List.mem_append_left _ member))
        otherPeers ⟨label, sorts, residual, step⟩ refuses

/-- Asynchronous subtyping is exactly fair-liveness replacement when the
candidate has one finite receive-only maximal path and every maximal path
of the expected endpoint is finite and receive-only. -/
theorem finite_receive_preciseness [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L} {performed : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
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
    obtain ⟨candidateLinear, candidateFollows⟩ := output.exists_path
    obtain ⟨expectedLinear, expectedFollows⟩ := input.exists_path
    have follows := prunedInput.source_path expectedFollows
    obtain ⟨tested, same, testerInputs⟩ := expectedPaths expectedLinear follows
    subst expectedLinear
    have rejected := candidateUnique _ (prunedOutput.source_path candidateFollows) ▸
      rejects _ _ candidateFollows expectedFollows
    obtain ⟨tester, testerValid, testerPath, refines⟩ :=
      exists_linear_receive_tester expectedValid.2.2 follows testerInputs
    obtain ⟨context, program, atHole, accepts, typed, reachable⟩ :=
      exists_error_replacement_of_finite_receive_paths value candidateValid expectedValid testerValid
        (.inr ⟨refines, Local.Unambiguous.of_validated expectedValid.1 expectedValid.2.1⟩)
        candidatePath testerPath candidateUnique candidateInputs testerInputs rejected
    exact (preserves context atHole Cfsm.emptyQueues).safeReplacementAt (atHole.symm ▸ candidateValid.2.2) accepts program typed reachable

end Mpst.Process.Async
