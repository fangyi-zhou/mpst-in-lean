import Mpst.Process.AsyncCharacteristicFailure
import Mpst.Scoped.AsyncPruningProperties

namespace Mpst.Process.Async

open Scoped (Global Local)
open Scoped.Local.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "LocalAct" => Global.LocalAction (Fin n) Label SortName
local notation "Linear" => Path Act

private theorem valid_linear [DecidableEq Label] {hole : Fin n} {tested : List LocalAct}
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1) :
    let expected := Global.linearEndpoint tested
    expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected := by
  induction tested with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons action rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := action
    obtain ⟨guarded, unique, peers⟩ := ih (fun action member => distinct action (List.mem_cons_of_mem _ member))
    refine ⟨?_, ?_, distinct _ List.mem_cons_self, peers, trivial⟩
    · simpa [Global.linearEndpoint, Scoped.Term.guarded, Scoped.Term.guardedFrom,
        Scoped.Branches.guardedContinuations] using guarded
    · simpa [Global.linearEndpoint, Scoped.Term.distinctLabels, Scoped.Branches.distinctAlternatives,
        Scoped.Branches.labels] using unique

private theorem linear_maximal_path {tested : List LocalAct} {path : Linear}
    (follows : Follows Local.observes (Global.linearEndpoint tested) path) :
    path = Path.prepend (tested.map Global.LocalAction.toAsyncAction) .end := by
  induction tested generalizing path with
  | nil =>
    have visible : Local.observes (Global.linearEndpoint ([] : List LocalAct)) .end := ⟨_, .end, rfl⟩
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨stops, _⟩ | ⟨_, _, _, ⟨_, observed, step⟩, _⟩
    · exact Path.eq_end stops
    · rw [Local.observes_functional observed visible] at step
      cases step
  | cons selected rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := selected
    have visible : Local.observes (Global.linearEndpoint ((direction, peer, label, sorts) :: rest))
        (.choice direction peer ⟨label, sorts, Global.linearEndpoint rest⟩ []) := ⟨_, .branch, rfl⟩
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, ended⟩ | ⟨first, next, head, move, tail⟩
    · cases Local.observes_functional ended visible
    · obtain ⟨_, observed, step⟩ := move
      rw [Local.observes_functional observed visible] at step
      cases first
      cases step with
      | choose member =>
        obtain ⟨rfl, rfl, rfl⟩ := Scoped.Local.Alternative.mk.inj (List.mem_singleton.mp member)
        rw [Path.eq_cons head, ih tail]
        rfl

private theorem receive_barrier (peer : Fin n) (pending : List Act) :
    (∀ prior ∈ pending, prior.direction = .receive ∧ prior.peer ≠ peer) ∨
      ∃ skipped obstruction later, pending = skipped ++ obstruction :: later ∧
        (∀ prior ∈ skipped, prior.direction = .receive ∧ prior.peer ≠ peer) ∧
        (obstruction.direction = .send ∨ (obstruction.direction = .receive ∧ obstruction.peer = peer)) := by
  classical
  induction pending with
  | nil => exact .inl (by simp)
  | cons first rest ih =>
    by_cases moves : first.direction = .receive ∧ first.peer ≠ peer
    · rcases ih with later | ⟨skipped, action, tail, rfl, before, blocks⟩
      · exact .inl (fun prior member => (List.mem_cons.mp member).elim (· ▸ moves) (later prior))
      · exact .inr ⟨first :: skipped, action, tail, rfl,
          fun prior member => (List.mem_cons.mp member).elim (· ▸ moves) (before prior), blocks⟩
    · refine .inr ⟨[], first, rest, rfl, by simp, ?_⟩
      cases direction : first.direction with
      | send => exact .inl rfl
      | receive => exact .inr ⟨rfl, Classical.byContradiction (fun other => moves ⟨direction, other⟩)⟩

/-- Asynchronous subtyping is exactly fair-liveness replacement against a
finite linear expected endpoint. Its actions may include sends and receives.
The candidate may branch, recurse, and use both directions. -/
theorem preciseness_of_finite_linear_expected [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate : L} {tested : List LocalAct}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1) :
    let expected := Global.linearEndpoint tested
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  let expected := Global.linearEndpoint tested
  have valid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected := valid_linear distinct
  let testRun : Run Global.localStep tested expected .end := Global.linearEndpoint_run tested
  constructor
  · intro subtype context _ queues
    exact liveReplacementAt_of_async_subtype subtype candidateValid.1 candidateValid.2.1
  · intro preserves
    apply Classical.byContradiction
    intro notSubtype
    have contradictError (error : ∃ (context : Sync.Context n Label Value) (program : Proc (Fin n) Label Value 0),
        context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        Typed program candidate ∧ CanReachError ⟨context.plug program, Cfsm.emptyQueues⟩) : False := by
      obtain ⟨context, program, atHole, accepts, typed, reaches⟩ := error
      exact (preserves context atHole Cfsm.emptyQueues).safeReplacementAt (atHole.symm ▸ candidateValid.2.2)
        accepts program typed reaches
    obtain ⟨output, prunedOutput, input, prunedInput, rejects⟩ := AsyncSub.not_iff.mp notSubtype
    obtain ⟨testerPath, followsInput⟩ := input.exists_path
    have testerEq := linear_maximal_path (prunedInput.source_path followsInput)
    obtain ⟨done, pending, cut, residual, chosen, walk, stillPruned, matched, blocked⟩ :=
      prunedOutput.exists_maximal_match (tested.map Global.LocalAction.toAsyncAction)
    have ownRun := Global.local_run_of_followTrace walk
    have prefixMatch : Refinement.MatchesPrefix
        ((done.map Global.LocalAction.ofAsyncAction).map Global.LocalAction.toAsyncAction)
        (tested.map Global.LocalAction.toAsyncAction) pending := by
      simpa only [Global.LocalAction.map_ofAsyncAction_toAsyncAction] using matched
    cases head : residual.head with
    | «end» =>
      have leftover : pending ≠ [] := by
        intro empty
        have ended : Follows Tree.observes residual .end := (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, head⟩)
        exact rejects _ _ (chosen.prepend_path ended) followsInput
          (testerEq.symm ▸ (empty ▸ matched).refines_of_complete)
      obtain ⟨_, observed, shape⟩ := stillPruned.heads
      rw [head] at shape
      cases shape
      have ended : Local.Exposes cut .end := by
        obtain ⟨visible, exposed, view⟩ := observed
        cases visible <;> first | exact exposed | cases view
      exact contradictError (exists_error_replacement_of_terminal_left_ended value valid valid (.inl rfl)
        testRun ownRun prefixMatch ended (.inl leftover))
    | choice direction peer first rest =>
      have ready : Scoped.Local.ObservedStep Tree.observes direction peer first.label first.sorts residual first.next :=
        ⟨_, head, .choose List.mem_cons_self⟩
      obtain ⟨next, original, _⟩ := stillPruned.back_step ready
      have step := Local.observes_step_iff.mp original
      cases direction with
      | send =>
        have impossible : ¬ ∃ skipped later, pending = skipped ++ ⟨.send, peer, first.label, first.sorts⟩ :: later ∧
            ∀ prior ∈ skipped, (⟨.send, peer, first.label, first.sorts⟩ : Act).CanOvertake prior := by
          rintro ⟨skipped, later, shape, legal⟩
          exact blocked ⟨⟨.send, peer, first.label, first.sorts⟩, first.next, skipped, later, ready, shape, legal⟩
        obtain ⟨context, program, atHole, accepted, typed, nonlive⟩ :=
          exists_nonlive_replacement_of_blocked_send_for_linear_test value valid valid (.inl rfl)
            distinct candidateValid.2.2 ownRun prefixMatch step impossible
        exact nonlive (preserves context atHole Cfsm.emptyQueues accepted program typed)
      | receive =>
        rcases receive_barrier peer pending with absent | ⟨skipped, obstruction, later, shape, crossed, barrier⟩
        · exact contradictError (exists_error_replacement_of_terminal_right_ended_with_inputs value valid valid
            (.inl rfl) candidateValid.2.2 testRun ownRun prefixMatch (fun prior member => (absent prior member).1)
            (direction := .receive) (peer := peer) (label := first.label) (sorts := first.sorts)
            (fun prior member => ⟨(absent prior member).1, Ne.symm (absent prior member).2⟩) .end step)
        · rcases barrier with sends | ⟨receives, samePeer⟩
          · obtain ⟨kind, active, label, sorts⟩ := obstruction
            change kind = .send at sends
            subst kind
            exact contradictError (exists_error_replacement_of_pending_output_deadlock value valid valid
              (.inl rfl) candidateValid.2.2 testRun ownRun (shape ▸ prefixMatch) crossed
              ⟨first.label, first.sorts, next, step⟩)
          · obtain ⟨kind, sender, label, sorts⟩ := obstruction
            change kind = .receive at receives
            change sender = peer at samePeer
            subst kind
            subst sender
            have refuses (after : L) : ¬ Local.Step .receive peer label sorts cut after := by
              intro accepts
              obtain ⟨continued, canRead, _⟩ :=
                stillPruned.retained_step Local.observes_functional (by decide) (Local.observes_step_iff.mpr accepts)
              exact blocked ⟨⟨.receive, peer, label, sorts⟩, continued, skipped, later, canRead, shape,
                fun prior member => ⟨(crossed prior member).1, Ne.symm (crossed prior member).2⟩⟩
            exact contradictError (exists_error_replacement_of_input_mismatch_before_output value valid valid
              (.inl rfl) candidateValid.2.2 testRun ownRun (shape ▸ prefixMatch)
              (fun prior member => (crossed prior member).1) (fun prior member => (crossed prior member).2)
              ⟨first.label, first.sorts, next, step⟩ refuses)

end Mpst.Process.Async
