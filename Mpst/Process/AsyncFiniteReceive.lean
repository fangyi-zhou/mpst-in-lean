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

/-- Every failed SISO refinement between finite receive-only paths has a
characteristic error witness when the candidate has a unique maximal path. -/
theorem exists_error_replacement_of_finite_receive_paths [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L} {performed tested : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (expectedPath : Follows Local.observes expected (Path.prepend tested .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
    (expectedInputs : ∀ action ∈ tested, action.direction = .receive)
    (failed : ¬ Refines (Path.prepend performed .end) (Path.prepend tested .end)) :
    ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩ := by
  obtain ⟨expectedNext, testWalk, testEnd⟩ := Follows.split_prefix expectedPath
  have testRun := characteristic_run_of_follow_trace testWalk
  have endedTester := exposes_end_of_follows_end testEnd
  obtain ⟨done, next, pending, split, matched, deferred, blocked⟩ :=
    passive_finite_refinement_failure candidateInputs expectedInputs failed
  have follows : Follows Local.observes candidate (Path.prepend done (Path.prepend next .end)) := by
    rwa [← Path.prepend_append, ← split]
  obtain ⟨candidateNext, ownWalk, residualPath⟩ := Follows.split_prefix follows
  have ownRun := characteristic_run_of_follow_trace ownWalk
  have prefixMatch : Refinement.MatchesPrefix
      ((done.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction)
      ((tested.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction) pending := by
    simpa only [toAsyncAction_map] using matched
  rcases blocked with ⟨rfl, leftover⟩ | ⟨action, tail, rfl, receives, blocked⟩
  · exact exists_error_replacement_of_terminal_left_ended value expectedValid expectedValid (.inl rfl)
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
    · exact exists_error_replacement_of_terminal_right_ended_with_inputs value expectedValid expectedValid
        (.inl rfl) candidateValid.2.2 testRun ownRun prefixMatch deferred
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
      exact exists_error_replacement_of_input_mismatch_before_output value expectedValid expectedValid (.inl rfl)
        candidateValid.2.2 testRun ownRun (shape ▸ prefixMatch)
        (fun prior member => deferred prior (shape.symm ▸ List.mem_append_left _ member))
        otherPeers ⟨label, sorts, residual, step⟩ refuses

/-- Asynchronous subtyping is exactly fair-liveness replacement for
guarded, unique finite receive-only paths with distinct peers. -/
theorem finite_receive_preciseness [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L} {performed tested : List Act}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (candidatePath : Follows Local.observes candidate (Path.prepend performed .end))
    (expectedPath : Follows Local.observes expected (Path.prepend tested .end))
    (candidateUnique : ∀ path : Linear, Follows Local.observes candidate path → path = Path.prepend performed .end)
    (expectedUnique : ∀ path : Linear, Follows Local.observes expected path → path = Path.prepend tested .end)
    (candidateInputs : ∀ action ∈ performed, action.direction = .receive)
    (expectedInputs : ∀ action ∈ tested, action.direction = .receive) :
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
    have rejected := rejects _ _ candidateFollows expectedFollows
    rw [candidateUnique _ (prunedOutput.source_path candidateFollows),
      expectedUnique _ (prunedInput.source_path expectedFollows)] at rejected
    obtain ⟨context, program, atHole, accepts, typed, reachable⟩ :=
      exists_error_replacement_of_finite_receive_paths value candidateValid expectedValid candidatePath expectedPath
        candidateUnique candidateInputs expectedInputs rejected
    exact (preserves context atHole Cfsm.emptyQueues).safeReplacementAt (atHole.symm ▸ candidateValid.2.2) accepts program typed reachable

end Mpst.Process.Async
