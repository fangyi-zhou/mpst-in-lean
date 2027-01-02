# A pending send and ECOOP 2023 Figure 7

The [Lean witness](Async/Core/Pending.lean) concerns the all-branches premise in
GR-Ctx-ii of the [published paper](https://mrg.cs.ox.ac.uk/publications/designing-asynchronous-multiparty-protocols-with-crash-stop-failures/main.pdf#page=12).
The [extended version](https://arxiv.org/pdf/2305.06238#page=12) also prints
that premise. This is an obstruction to the configuration-to-global direction
of Theorem 11 under that reading.

Let A be unreliable and B reliable. All messages have empty payloads.
The code uses `false` for Ping and `true` for Pong.

```text
A → B {
  Ping. A → B { Pong.end, crash.end },
  crash.end
}
```

1. A projects to `B!Ping.B!Pong.end`. B can detect failure at either input.
   The theorem `initial_projection` computes both roles with the executable
   projector. Theorems `first` and `reachable` establish the first send in
   the two semantics.
2. Ping is in flight. The sender projects to the selected continuation and
   the receiver retains the outer menu. The only nonempty queue contains Ping.
   Theorem `exact_middle` checks the runtime projection and all-branch queue
   association, including the unselected recovery continuation after removing
   the queue head. No strict subtyping is needed.
3. The configuration admits the Pong output immediately. In the global type,
   only GR-Ctx-ii could lift it through the pending Ping. A is distinct from B,
   but the outer recovery continuation is end and cannot emit Pong.
   Theorem `counterexample` pairs the enabled output and association with the
   absence of a matching global successor.

### Where the proof needs a different argument

In the [extended proof of Theorem 11, output case, page 54](https://arxiv.org/pdf/2305.06238#page=54),
the pending case refers back to the ready case. At a ready prefix an independent
actor is outside both participants and has a merge over all continuations.
At a pending prefix the sender can itself be that actor. Definition 3 gives
it only the selected continuation. A move of this projection gives no move of
the discarded recovery continuation. The witness has no failed roles or
dagger annotations, so the consistency conditions in Appendix B.1 are trivial.
The issue already appears without a crash taking place.

The alternative `PendingRule.selectedOnly` advances just the chosen continuation.
Theorem `selected_send` checks this step. This alone does **not** repair the
general correspondence proof. Definition 10 A4 also quantifies over every
continuation after popping Ping. The unselected end would then have to account
for a nonempty Pong queue. Theorem `queues_block_repair` proves the resulting A4 contradiction. A repair
must revisit queue association too.
The stream model tracks only the selected future, so its existing theorem
does not establish the printed rule.

The formal result is about the Lean transcription. It does not decide the
authors' intent or establish that every later formulation shares the issue.

## Candidate change

[Selected.lean](Async/Core/Selected.lean) keeps all-branch checking at ready choices.
At a pending choice it follows only the selected continuation after removing the
data head, or after observing the empty queue for detection. `Exact.selected`
shows that this admits every previously exact association. `Pending.matched`
checks both endpoints and queues before and after Pong, with matching global
and local steps. This establishes the repair for this example only.

## Independent actors expose another obligation

The [four-role example](Async/Core/Independent.lean) starts with a pending A to B
transmission. Both the Ping and recovery branches contain the same C to D
output. All four endpoint projections and the queues match. C can send while B
waits. With only the selected branch updated, the new projections of C in the
two alternatives are end and an output to D. `Independent.no_common` proves
there is no common structural subtype. The executable projector rejects the
merge, checked by `#guard`. Theorem `unique` rules out a different global
successor under the selected-only policy for this action.

One candidate is to follow the selected branch for **all** roles except the
blocked receiver. `committed_match` checks that change on this witness. The general proof below
also handles nesting, role removal and the receiver's menu.

## Committed runtime semantics

The candidate lives in `Mpst.CrashStop.Async.Protocol.Committed`. Import
`Mpst.CrashStop.Async` and use `Committed.transition` on failure-set and
runtime-term pairs. Keep the original `Protocol.Move .allBranches` for the
published reading. The Scribble dialect and the classical calculus are unchanged.

Let `p ⇝ q : j {Gᵢ}` denote a pending choice whose sender selected j.
For an ordinary action α the proposed context rule is

```text
         Gⱼ —α→ G′ⱼ      subject(α) ≠ q
  ─────────────────────────────────────────────
  p ⇝ q : j {Gᵢ} —α→ p ⇝ q : j {Gᵢ}[j := G′ⱼ]
```

- Before the send, independent actions still have to be available in all
  continuations. After it, only the selected continuation advances.
- At the pending prefix, q retains its input menu. Every other role follows j.
  Apply this recursively under other prefixes and binders. An implementation
  that previously merged inputs can retain a wider menu, so association
  permits structural subtyping. Only the selected branch accounts for the
  queues after stripping the data head. Detection requires an empty queue.
- Failure is a whole-session operation. Check that the unreliable role is
  still active in its committed view and remove it throughout the session.
  A sender mentioned only by a message in flight cannot crash after ending.

[Committed.lean](Async/Core/Committed.lean) proves agreement on all initial terms
and the non-receiver equation for any selected index. [CommittedStep.lean](Async/Core/CommittedStep.lean)
proves lifting through a pending prefix, the receiver ordering barrier and
the failure rule in both directions. [CommittedExamples.lean](Async/Examples/Committed.lean)
checks the two counterexamples under this single definition, a recursive
two-message run, detection after draining Ping, and an independent message
that survives the other receiver's failure.

### Correspondence results and limits

`Associated f g s` relates a configuration to an exact projection by structural
subtyping with identical queues. [Correspondence.lean](Async/Correspondence/Forward.lean)
proves `operational_correspondence` for this committed semantics.

- Every configuration step, including a crash, has a global step with
  the same action and an associated successor.
- If the global state can step, both sides can take a common ordinary
  action and remain associated. For example, a sender implementing
  only Yes can match a global choice between Yes and No by choosing Yes.
  The theorem does not require the implementation to send No.
- `Checked.run` matches every finite run of a refinement of the initial
  configuration, preserving the exact action sequence. `Checked.reachable`
  gives both directions at any globally reachable state with an associated
  configuration.

The source checks require guarded recursion, distinct labels, coverage
of unreliable senders and successful executable projection for every role.
[Shape](Async/Removal/Shape.lean) and [syntax validity](Async/Removal/SyntaxPreservation.lean)
track the runtime assumptions. They follow from the source checks and are
preserved by global transitions. [Semantic projection](Async/Projection/SemanticProjection.lean)
covers both plain and full merge. [Actor exposure](Async/Association/ActorExposure.lean)
derives finite search through hidden choices and recursion, while
[crash retention](Async/Removal/CrashRetention.lean) proves that removing a role
preserves every survivor's implementation.

The following specialised results give more detail about particular cases.

- [SenderMatch](Async/Association/SenderMatch.lean) proves that every implementation
  send on the ready channel has a matching global step and associated
  successor, including loss. `PlainAway` requires plain recursive projection
  for live roles other than the receiver. With a live sender, `sender_progress`
  finds a common send. Output narrowing can remove a particular label.
- [ReceiverProjection](Async/Association/ReceiverProjection.lean) proves
  `receiver_correspondence` for a pending prefix. Only its receiver needs
  plain projection. A selected recovery label requires a failed sender.
  [ReceiverMatch](Async/Association/ReceiverMatch.lean) gives the matching transitions,
  associated successors and uniqueness on both sides for ordinary actions
  by this receiver. Buffered data takes priority even after sender failure.
- [HeadProgress](Async/Safety/HeadProgress.lean) proves `common_step` for every
  associated implementation of a `ProductiveHead`. It covers the preceding
  cases under finitely many leading binders. Each binder needs an `Opens`
  proof that the old live projections implement the unfolded ones and that
  unfolding admits empty live queues. These premises refer only to the
  global term and failure set. Neither transition is assumed.

### A loop hidden by failure

[SilentLoop](Async/Correspondence/SilentLoop.lean) starts with the checked protocol

```text
C → A : Hello . μt. A → B { Ping.t, crash.t }
```

Only A may fail. After Hello is delivered, C has finished. Crashing A
commits the loop to recovery. B still observes detection at each iteration.
For C, removing the pending prefix and retaining the binder literally would
give μt.t. The projector rejects this term, so no matching crash successor
could have a projection for C (`no_unrepaired_match`). This is a defect of
the first committed projection in this repository.

`rebind` contracts a cycle to end when focusing newly exposes a return to
the same binder with no intervening communication. `returnsTo` follows
nested binders with the corresponding index shift. `focus_initial` still
holds for every source term. The source guardedness check is unchanged.
`after_crash` proves exact association and `detect_loop` checks the observable
self-loop in both systems.

[CorrespondenceExamples](Async/Examples/Correspondence.lean) checks the
head premises before and after the crash, applies the sender proof to
Hello and loss, and derives association through delivery followed by detection.

### Forward correspondence under pending messages

[PendingForward](Async/Correspondence/PendingForward.lean) defines `Forward R f e g` for
a fixed action and all associated implementations. The proof of
`pending_forward` distinguishes the blocked receiver from every other actor.

1. For the receiver, use uniqueness of the matched input.
2. For another actor, commute the input ahead of the action using
   [InputDiamond](Async/Correspondence/InputDiamond.lean). Appending to the same FIFO
   preserves its old head. Detection excludes an append by the dead sender.
3. Apply forward simulation in the selected continuation. Lift that global
   step through the pending message, restore the queue head, and use the
   blocked endpoint's original implementation in the new association.

This requires an ordinary action, a marked and plainly projected input,
and `Retains` for the blocked receiver. The latter allows the old projection
to be a structural subtype of the new one. Equality would rule out useful
unfoldings. `Forward.unfold` uses the same `Opens` conditions as common progress.

[Pipeline](Async/Journal/Pipeline.lean) derives this receiver condition for sends
through any finite sequence of pending prefixes to the same receiver.
Senders can differ. The selected path must end at the ready channel and
satisfy the projection and marking checks in `Pipeline`.

[ContextExamples](Async/Examples/Context.lean) also proves forward simulation
for the four-role independent send. For the recursive Ping protocol,
`backlog_forward` handles every finite queue length. `backlog_reachable`
constructs matching runs with exactly n sends and a still-folded receiver.
`backlog_drain` gives matching runs back to the loop from any associated
implementation with that backlog.

### Independent steps before a choice

At a ready choice, neither principal has entered a continuation yet.
[ActorForward](Async/Correspondence/ActorForward.lean) isolates the acting endpoint and
queue alignment. `ActorForward.forward` recovers full association when the
old projections of the other live roles still implement the new ones.

[MatchContext](Async/Association/MatchContext.lean) matches the same action in every
branch of an open choice, including recovery. Uniqueness of the acting
endpoint's continuation gives a common residual for the merge.
[QueueContext](Async/Association/QueueContext.lean) handles independent actions under
a pending prefix, including a send that appends to the same FIFO.
[ReadyExamples](Async/Examples/Ready.lean) proves that
C can send to D and D can receive while A's choice with B is still open.

### Failure and finite runs

[RemovalQueues](Async/Removal/RemovalQueues.lean) proves that successful role
removal preserves queue alignment for any runtime term with payload-free
recovery labels. Incoming queues close, while messages already sent by the
failed participant remain available to live receivers. `tagged_initial`
derives the payload condition from the source coverage check.

[CrashForward](Async/Correspondence/CrashForward.lean) uses this result to match local
crashes. `CrashReady` requires activity, successful removal and structural
compatibility of the survivors' projections when an unreliable live role's
projected endpoint has not finished. `ForwardAt.step` combines this with
ordinary forward simulation. `forward_run` matches every finite local run
if these obligations hold in every reachable global state.

[SilentCorrespondence](Async/Correspondence/Silent.lean) discharges the
failure obligations at the recursive Ping loop above. After A fails,
`match_local` and `match_global` match individual steps in both directions
for every associated implementation. Only B's detection is possible.
`stays_associated` proves preservation along every finite local run and
`trace_iff` proves equality of the finite trace languages in this state.

### Projection guarantees

The [safety, deadlock freedom and fair liveness proofs](README.md#multiparty-projection-guarantees)
use the committed repair. The counterexample to the printed all-branches
rule still applies.
