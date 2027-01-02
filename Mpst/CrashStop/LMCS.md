# Crash-stop MPST in Lean and the LMCS paper

This is a guide to Barwell, Hou, Yoshida and Zhou,
[Crash-Stop Failures in Asynchronous Multiparty Session Types](https://lmcs.episciences.org/15526/pdf)
(LMCS 21(2), 2025). Numbering below is from the journal. The
[stream fragment](README.md#asynchronous-fragment) uses ECOOP numbering.

The main proof chain uses **committed global reduction and structural
endpoint refinement**. It starts with a closed, guarded global type with
distinct labels, recovery coverage and a successful projection at every
role. [`Checked`](Async/Correspondence/Forward.lean) packages those checks.
Use [`Checked.by_projection`](Async/Safety/Guarantees.lean) for the configuration
guarantees. For a network typed at those projections use
[`Checked.session`](Async/Process/Session.lean), then any of the four session
theorems below. All names are relative to `Mpst.CrashStop.Async` or
`Protocol.Committed` unless otherwise qualified.

## Why structural subtyping is used

Definition 4.4 disallows adding a crash input. Definition 4.3 takes the
union of receive menus. These rules conflict even for a projected source
with one fixed reliability policy. In the [checked example](../../examples/CrashStop/JournalMerge.lean)
only A can fail. A, B and C are roles 2, 0 and 1 respectively.

```text
A → B {
  b.     B → C { a.end, crash.end },
  crash. B → C { a.end }
}
```

Coverage requires a handler for A. It permits a handler for reliable B.
C initially receives from B with both labels. If A crashes and B detects
it, the unique global continuation offers only a. C has taken no step.
Its implementation still offers both labels.

* `source_checked` and `actual_projection` check the source and all three
  relevant views of C. `projected_gap` proves that the retained type is
  structurally below the residual projection but fails journal subtyping.
* `unique_residual` and `reachable_gap` check the trace and structural
  association. No exact projection of that residual relates to the
  reached configuration via `Journal.Implements`. The additional detection
  is disabled. This example uses the committed semantics and permits
  optional handlers for reliable senders.
* In general, [`Refines.detections_after`](Async/Liveness/Detection.lean) matches
  every finite implementation run from a safe reference with a reference
  run on the same trace. The final states enable precisely the same
  detections, channel by channel. Safety is essential in the forward
  proof. A waiting input, a failed sender and an empty queue already
  force the reference to offer recovery.
* [`Journal.Sub.below`](Async/Journal/Bridge.lean) embeds the journal
  relation on well-formed implementations. [`Checked.journal_session`](Async/Liveness/Detection.lean)
  admits these implementations at the start. Preservation uses the
  weaker structural relation. It does not require every intermediate
  projection to retain the journal restriction.

This establishes sufficiency for this model and these guarantees. It
does not establish contextual preciseness of the structural relation.

## Definitions and main results

### Local types and global reduction

| LMCS | Lean counterpart and scope |
|---|---|
| §3, Def. 3.1 | [Network.Reduces](Async/Process/Syntax.lean) uses one value-carrying program per role, a finite role domain and pairwise FIFOs. Failed endpoints and unavailable queues use `none`. Evaluation and unfolding occur within program steps. |
| Def. 4.1, Rem. 4.2 | [OccursIn](Async/Liveness/RoleOccurrence.lean) inspects every continuation. A pending prefix contributes only its receiver. [LiveRole and CrashedRole](Async/Core/Annotations.lean) use the failure map to classify occurrences. [General](../../examples/CrashStop/General.lean) distinguishes these sets from the [retained participant test](Async/Core/Participants.lean) used for runtime traversal. |
| Def. 4.3 | [Protocol.project](Async/Projection/Projection.lean) uses scoped recursion and plain or regular full merge. [Committed.project](Async/Core/Committed.lean) keeps the receiver menu and follows the selected branch for other roles. |
| Def. 4.4, Lem. 4.5 | [Journal.Sub](Async/Journal/Merge.lean) models live, unfolded local types. [Sub.refl](Async/Journal/Bridge.lean) requires well-formed observable menus throughout. `Sub.trans` proves transitivity. Stopped roles agree separately via `Option.Rel`. |
| Lem. 4.6 | [lower_iff](Async/Journal/Merge.lean) gives an exact crash-agreement condition. [merge_below](Async/Journal/Bridge.lean) proves the structural bound without it. |
| Lem. 4.7 | [greatest](Async/Journal/Merge.lean) proves the common-bound implication without assuming agreement. |
| Lem. 4.8 | [monotone_indexed](Async/Journal/Merge.lean) assumes recursive agreement on the left family. [Finite counterexamples](README.md#journal-merge-laws) refute unrestricted 4.6 and 4.8 under the printed menu rules. |
| Defs. 4.9–4.10 | [Action](Async/Core/Semantics.lean), [remove, mark and after](Async/Core/Runtime.lean). The failure map records crashes independently of the surviving syntax. |
| Def. 4.12, Fig. 7 | [Committed.Reduces](Async/Core/CommittedStep.lean) uses the selected continuation for a pending message. A failure removes a role throughout the session. See the [obstruction and repair](PENDING.md) for the all-branches rule and queue association. |
| Rem. 4.13, Lem. 4.14 | [recorded_crashes and Reduces.no_revival](Async/Core/Annotations.lean) prove trace provenance and all three role implications. [Reduces.occurs](Async/Liveness/RoleOccurrence.lean) handles unfolding, removal and intervening actions. |
| Def. 4.15, Lem. 4.16 | [WellAnnotated.step, WellAnnotated.run and reachable_annotations](Async/Core/Annotations.lean) preserve reliability, recorded failures and disjointness. The last two clauses follow from the representation. [Shape.step](Async/Removal/ShapePreservation.lean) separately maintains coverage and valid pending indices. |

### Configuration and process guarantees

| LMCS | Lean counterpart and scope |
|---|---|
| Defs. 4.17–4.18 | [Config and Step](Async/Core/Semantics.lean) track send, receive, loss, crash and detection with exact payload signatures. |
| Def. 4.19 | [Exact and Associated](Async/Core/Committed.lean) use [SelectedQueues](Async/Core/Selected.lean) and [Refines](Async/Core/Subtyping.lean). Only the selected continuation contributes pending queue obligations. |
| Thms. 4.20–4.21 | [operational_correspondence](Async/Correspondence/Forward.lean) requires shape, validity and association. Forward preserves the exact action. Reverse obtains a common step because a sender may narrow its choice. `Checked.run` iterates forward correspondence. |
| Defs. 4.24, 4.26–4.28 | [SafetyProperty, DeadlockFree, Path.Fair, Path.Live and Live](Async/Safety/Definition.lean). An arbitrary finite prefix may contain crashes. A fair suffix has no new crashes. |
| Lem. 4.30 | [Realized.safe](Async/Safety/ProjectionSafety.lean), [Realized.quiescent and Realized.deadlockFree](Async/Safety/ProjectionProgress.lean), [Realized.live](Async/Safety/Guarantees.lean). Stuck survivors expose end. Literal syntactic end for arbitrary refinements requires canonical ends. |
| Thm. 4.31 | [Checked.by_projection](Async/Safety/Guarantees.lean) supplies all three results, including [canonical ends](Async/Projection/CanonicalEnds.lean) for the executable initial projections. |
| §5.1 | [Process.Typed](../Process/Core/Typing.lean), [Network.Typed](Async/Process/Syntax.lean) and [Session](Async/Process/Session.lean) relate programs, queues and a governing global type. |
| Thm. 5.2 | [Session.subject_reduction](Async/Process/Session.lean) preserves session typing with a matching global action. |
| Thm. 5.3 | [Session.fidelity](Async/Process/Session.lean) supplies a common global and concrete step, allowing the program to resolve internal choice. |
| Def. 5.4, Thm. 5.5 | [Session.deadlock_free](Async/Process/Session.lean) proves surviving programs terminate with empty incoming queues and only failed receivers have unavailable queues. No canonical-end premise is needed. |
| Def. 5.6, Thm. 5.7 | [Session.live](Async/Process/Session.lean) gives finite continuations after every reachable prefix. [Drains and Answers](Async/Process/Liveness.lean) preserve the original value and input. The residual FIFO may include intervening appends after its original tail. Literal tail equality is not claimed. |

## Appendix proof dependencies

This index distinguishes supporting arguments from standalone certifications
of the appendix statements. The dependency structure differs from the paper.

| Appendix | How the proof is discharged or replaced |
|---|---|
| A.1, A.1–A.4 | [Occurrence preservation](Async/Liveness/RoleOccurrence.lean), [removal](Async/Removal/ShapeRemoval.lean) and [projection activity](Async/Liveness/Activity.lean) provide the needed implications. The last uses focused views. |
| A.2, A.5–A.9 | Reflexivity, transitivity and merge are above. [Observable heads](Async/Journal/Merge.lean) handle inversion and unfolding. [retains_removal](Async/Removal/CrashRetention.lean) uses structural refinement for surviving roles. |
| A.3, A.10–A.11 | [Opening binders](Async/Projection/OpenView.lean), [head progress](Async/Safety/HeadProgress.lean) and [exposure progress](Async/Safety/ProjectionProgress.lean) replace the separate unfolding and progress arguments. |
| A.4, A.12–A.16 | The domain is fixed by `Fin n`. [Endpoint](Async/Correspondence/PendingForward.lean) and [queue](Async/Association/QueueContext.lean) frame proofs handle ordinary steps. [Step](Async/Core/Semantics.lean) fixes crash updates. [Receiver inversion](Async/Association/ReceiverInversion.lean) supplies the uniqueness needed in the proof. |
| A.5, A.17–A.19 | [Associated.unfold](Async/Safety/HeadProgress.lean), [retains_open](Async/Projection/OpenView.lean) and [Refines.unfold_endpoint](Async/Core/Subtyping.lean) supply the directions used. |
| A.5, A.20–A.24 | [Semantic projection](Async/Projection/SemanticProjection.lean), [head safety](Async/Safety/HeadSafety.lean), [receiver inversion](Async/Association/ReceiverInversion.lean) and [queue contexts](Async/Association/QueueContext.lean) support the two [correspondence directions](Async/Correspondence/Forward.lean). |
| A.6–A.8, A.25–A.27 | The three results for 4.30 above use [fair progress](Async/Liveness/FairProgress.lean), [drainage](Async/Liveness/FairDrain.lean) and [response](Async/Liveness/FairResponse.lean). |
| B.1–B.5 | [Typed heads](../Process/Core/Head.lean) and [substitution and preservation](../Process/Core/Typing.lean) support the network proofs. Lean values and receive functions replace the separate expression and value-substitution calculus. No general precongruence theorem is asserted. |
| B, Thms. 5.2–5.7 | [Preservation](Async/Process/Syntax.lean) and [fidelity](Async/Safety/Fidelity.lean) connect the two semantics. [Scheduling](Async/Process/Schedule.lean) and [fair execution lifting](Async/Process/Fairness.lean) supply the existence and fairness steps needed by 5.7. |

## Section 6 and reproducibility

[NBAC](../../examples/CrashStop/NBAC.lean) encodes the recursive four-role
protocol of [Figure 10](https://lmcs.episciences.org/15526/pdf#page=26).
Broadcast is sequential, only the leader is unreliable, and promotion
terminates the session after the replacement decision. `projections`
checks four independently specified endpoints including their reified
binders. [Figure 11](https://lmcs.episciences.org/15526/pdf#page=27)
prints an additional `enact` for m1 after its own rejection. Both
continuations for that vote in Figure 10 rule out enactment. The checked
projection offers only `abort` and `promote` there.

`sessionLive` instantiates the theorem for characteristic programs which
take the first allowed output and accept all inputs. As in Figure 12,
m1 votes to accept. The configuration traces exercise the wider set of choices allowed
by the types, including votes these particular programs do not send.
`recovery_runs` covers every vote pair before and after delivery of votes
to the leader. `recursive_run` checks every normal voting combination
followed by another round. `buffered_crash` and `drain_and_resume` check
failure with an answer in flight. `global_run` lifts the concrete type
traces through correspondence. The proof concerns protocol guarantees and trace
witnesses. Atomic commitment for arbitrary applications is outside its scope.

From the repository root, run

```sh
lake build
lake env lean examples/CrashStop/General.lean
lake env lean examples/CrashStop/JournalMerge.lean
lake env lean examples/CrashStop/NBAC.lean
```

The general results are proof terms. Some closed example checks use
`native_decide`, which trusts Lean's native evaluation. [Replay.run](Async/Liveness/Replay.lean)
returns a derivation on success. Failure may indicate insufficient unfold
fuel and cannot establish impossibility.
