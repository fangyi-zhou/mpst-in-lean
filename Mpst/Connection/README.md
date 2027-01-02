# Explicit connections

Import `Mpst.Connection.Correspondence.Complete` for projection and the correspondence
theorem. Import `Mpst.Connection` for the full development, including
safety, progress and the counterexamples. `Mpst.Comparison.Connection`
provides the classical comparison.

The dialect marker is `(*# Connection #*)`.
The lexer recognises it and prevents the classical frontend from consuming
these documents. Construct protocols in Lean. There is no connection
Scribble parser or code generator yet.

## A reconnecting session

[Reconnect.lean](../../examples/Connection/Reconnect.lean) implements this loop.

1. A requests a connection to B with label `true`. B accepts it.
2. A sends the data label `false` to B.
3. Both roles disconnect and return to the start.

A may close its incoming direction before B reads the data. B can still
read from A, but neither side can send again. The next handshake has to
wait for both directions to close. The proof also covers B reading first
and either role closing first after the read.

Run the checked examples from the repository root.

```sh
lake build
lake env lean examples/Connection/Reconnect.lean
lake env lean examples/Connection/Travel.lean
lake env lean examples/Connection/Validation.lean
lake env lean examples/Connection/Relay.lean
lake env lean examples/Connection/DataChoice.lean
lake env lean examples/Connection/Repeat.lean
lake env lean examples/Connection/Optional.lean
lake env lean examples/Connection/Outer.lean
lake env lean examples/Connection/Stream.lean
```

## From global syntax to sessions

The source is Hu and Yoshida, [Explicit Connection Actions in Multiparty
Session Types](https://www.doc.ic.ac.uk/~rhu/scribble/fase17-long-draft.pdf#page=7),
FASE 2017, extended draft.

* [Projection](Core/Projection.lean) puts each Figure 2 interaction on an
  alternative of a scoped term. Every link has distinct endpoints. The
  label type is a parameter and the payload sort type is empty. Recursion
  uses scoped de Bruijn variables. The role-enabling check traverses each
  binder once and stops at variables. A choice enables its sender and
  the selected peer. A global disconnect involves both peers and must
  be a unary prefix.
* The projection tracks which jumps have crossed no local action. It
  drops those jumps and termination alongside visible alternatives,
  retains equal silent results, and checks a common input peer or an
  output menu. It requires unary retained alternatives as in the core
  rules. It does not flatten nested menus. A vacuous binder may remain
  around an observable body. [Travel.lean](../../examples/Connection/Travel.lean)
  shows why inactivity uses the accept menu exposed by unfolding.
* Closing a binder removes a self-loop with no action but preserves jumps
  to enclosing binders. [BinderPolicy.projected_step](Core/Binding.lean) proves
  that, under any closing substitution, unfolding the projected binder
  preserves exactly the same local actions and successors. The [general correspondence
  proof](Correspondence/Complete.lean) uses this local law. [Outer](../../examples/Connection/Outer.lean)
  exercises a return through a nested binder.
* `compile_iff` characterises successful compilation by the source checks
  and each role's computed projection. `project_valid` proves guardedness
  and distinct local actions. [Validation.lean](../../examples/Connection/Validation.lean)
  shows that successfully projecting an initial data transfer can still
  leave an unconnected receiver. Safety requires a separate argument.

## Observations and queues

[Session steps](Core/Semantics.lean) implement Figure 3 over role-indexed
transition systems. [LocalStep](Core/Projection.lean) instantiates those systems
with recursive types. Unfolding is silent. A handshake is one visible event
with two subjects. Each data transfer has separate send and receive events.
A global disconnect projects to two unilateral local actions.

The paper indexes a queue by receiver first. In Lean `c.sender` sends to
`c.receiver`. The receiver closes `c`. The buffer values `none` and
`some []` distinguish a disconnected direction from a connected, empty one.
A handshake requires two disconnected directions and creates two empty
queues. A send checks both directions, including the reverse link it reads
without changing. A receive checks only its matching FIFO head. Disconnect
requires an empty incoming FIFO.

[Independent.commute](Correspondence/Independence.lean) swaps adjacent steps with disjoint
subjects and disjoint accessed directions while preserving the final state.
This is a sufficient independence criterion. The [CFSM comparison](../Comparison/Connection.lean)
uses an explicitly connected starting state. `data_iff`, `embed_run` and
`reflect_run` give step and finite data-run correspondence at unlimited
capacity. The ordinary connection initial state has every link disconnected.

## Safety, progress and capacity

[Safety](Correspondence/Safety.lean) covers §3.2's reception, connection, disconnect,
unconnected, synchronisation, orphan and unfinished-role errors. Inactivity
means termination or being at the original accept-only menu from one peer.
`Safe.final` proves that a safe final state has only inactive roles and
no queued messages.

Progress quantifies over every reachable state. Each active role can
eventually act, every offered request can reach its matching accept without
the requester acting, and each channel can drain without its sender acting.
The last clause reads the sender restriction in §3.2 per channel. Witnesses
may differ across channels. This is existential progress, with no scheduler
fairness assumption. The reconnect example additionally proves reachability
of the common initial state from each of its seven phases.

`some k` bounds each queue separately. Zero disables sending. `none` as a
capacity means unbounded. [NoOverflow.lift](Analysis/Capacity.lean) applies to any
endpoint system. At every bounded reachable state each offered send with
both directions connected must have space. Under that hypothesis every
unbounded run replays with the same events and states at the chosen bound.
Bounded safety and progress then transfer.

[loop_verified](../../examples/Connection/Reconnect.lean) combines actual
projection, closure of a seven-state invariant at capacity one, the
no-overflow proof, and the lifting theorem. This example proves its
invariant directly. The draft policy below shows why a
capacity-one check alone needs justification.

### Allowing unbounded queues

[Prompt.lift](Analysis/Prompt.lean) transfers safety and progress from capacity one
when every queued head in every capacity-one reachable state has a
[ready receiver](Correspondence/Eager.lean). The receiver must be active, accept that
head with a unique successor and offer only inputs from that sender.
This is a constraint on the available actions, not a scheduling assumption.

[The proof](Correspondence/Cover.lean) commutes forced receives past competing steps.
It relates an unbounded state to a capacity-one reachable state by consuming
excess messages while retaining the last message on each nonempty FIFO.
[Table.unbounded](Analysis/PromptCheck.lean) checks the premises with a finite table.
[Stream](../../examples/Connection/Stream.lean) needs three states even though
every finite backlog is reachable and `NoOverflow` fails.

## Global and endpoint correspondence

[Core/Global.lean](Core/Global.lean) defines an independent global semantics for this
repository. The FASE draft gives session reduction in Figure 3. The following
shared-path account is an additional design choice.

* A `Route` follows a finite path through the global syntax, unfolding
  recursion and selecting one alternative at a time. It can stop at any node.
* A history is `Compatible` if there is **one** route on which every role's
  observed ports form a prefix of its view. Roles can be at different positions.
  The witness may change when a history grows. There is no observable branch
  decision beyond the recorded actions.
* A `Move` appends one event, checks compatibility and updates the queues.
  This permits independent actions to run ahead and sends to remain in flight.
  The global check never calls projection. Both semantics use `QueueRule`.

[Correspondence/Simulation.lean](Correspondence/Simulation.lean) relates a global history to
endpoint states reached by exactly that history with identical queues.
`Forward` and `Backward` require a matching **single event** preserving the
relation. The initial pair is related. For a successful compilation,
`correspondence_iff` proves the two conditions together are equivalent to
the following test on every history executable by the queues alone.

> A common global route exists exactly when every projected endpoint can
> execute its own observed port sequence.

The proof uses determinism of projected controls to recover the very same
endpoint state at a prefix. [Core/Linear.lean](Core/Linear.lean) proves successful
compilation and both directions for **every finite sequence** of handshakes,
messages and disconnects at any capacity, including unbounded queues.
This result allows concurrent schedules. It makes no safety assumption and
does not guarantee that a sequence can finish.

## Correspondence from projection

[Correspondence/Complete.lean](Correspondence/Complete.lean) proves both step simulations for **every
successfully projected global type** under the default binder rule, at every
capacity. No additional certificate, search fuel or safety hypothesis is needed.

```lean
import Mpst.Connection.Correspondence.Complete
open Mpst.Connection Mpst.Connection.Choreography

example {n : Nat} {L : Type} [DecidableEq L] {g : Global n L 0}
    {ls : Fin n → Local n L 0} (proj : ∀ r, project g r = some (ls r))
    (k : Capacity) : Forward g ls k ∧ Backward g ls k :=
  of_projection proj k
```

Use `projected_correspondence` given `compile g = some (endpoints ls)`.
The executable `verifiedCompile g` returns a family with the compilation
equation and both proofs. `verifiedCompile_isSome` proves it accepts exactly
the same sources as `compile`. Code using the former binary checker
can replace `certifiedCompile g fuel` with `verifiedCompile g` and use
`projected_correspondence` directly on the compilation equation.

* **Global to local.** [Residual](Correspondence/Residual.lean) keeps the open global and
  local terms with their closing substitutions. Each global arm projects to a
  local step for its participants. A skipped role may retain extra inputs
  or return to a remembered binder. This avoids projecting unfolded sources.
* **Local to global.** [Role enabling](Core/Role.lean) and [menu projection](Core/Menu.lean)
  force an output at a decision to select an actual global arm. [Output](Analysis/Output.lean)
  also proves that a receiving role can only listen to the expected peer.
  FIFO histories distinguish handshakes from data even with the same label.
  When [observations remain](Correspondence/Demand.lean), [causality](Analysis/Causal.lean)
  guarantees that some role has an output or disconnect as its next action.
  Follow a finite path to that participant until a pending action is consumed,
  then induct on the number left.

[Travel](../../examples/Connection/Travel.lean) handles a three-way recursive
choice. [Validation](../../examples/Connection/Validation.lean) reuses a label
for a handshake and a message. The latter illustrates why correspondence
alone does not ensure safe communication.

## Finite prefixes and periodic behaviour

[Analysis/Lasso.lean](Analysis/Lasso.lean) proves successful compilation and both directions
for every protocol of the form `P · μX. W · X`, where P and W are finite
interaction sequences and W is nonempty. Both may contain connections,
messages and disconnects. A participant absent from W ends after its view of P.

[Analysis/Periodic.lean](Analysis/Periodic.lean) explains why disjoint groups can run ahead.
For example, after connection setup, take W to be A→B followed by C→D.
One pair may execute many rounds while the other is idle. Each finite local
history fits into some number of copies of its own view of W. The maximum
over roles gives one common global path. No barrier is inserted.

## Branching examples

| Checked example | What it exercises |
| --- | --- |
| [Relay](../../examples/Connection/Relay.lean) | Handshake choice between a periodic relay and a finite notification |
| [DataChoice](../../examples/Connection/DataChoice.lean) | Buffered choice after setup, with B choosing the reply inside A's branch |
| [Repeat](../../examples/Connection/Repeat.lean) | A chooses repeat or exit on each iteration, B forwards the decision to C |
| [Optional](../../examples/Connection/Optional.lean) | The supplier skips any number of quotes and joins only on payment |

All four examples prove compilation and both step directions using only
standard Lean axioms. Run them with `lake env lean` after `lake build`.

### Why unfolding before projection can fail

In the binary [Optional](../../examples/Connection/Optional.lean) example the
supplier projects to `μX. customer??pay.end`. In the quote arm the supplier
has no action, so projection drops the unguarded jump. Unfold the global
binder first and that arm now projects to a whole recursive type. Figure 2's
menu rule cannot join it with the payment input. Lean proves that projection
of the unfolded source fails for the supplier even though both simulations
hold for the original source.

The [residual proof](Correspondence/Residual.lean) keeps the original projected control
and its closing substitution as it follows each global path. It never has
to merge that unfolded choice again.

## A hidden jump breaks both directions

The default `compile` preserves outer jumps. `BinderPolicy.draft.compile`
retains the earlier reading for comparison. The negative results below
use that draft policy. The default compiler rejects the witness because
B and D cannot silently discard a guarded jump to the outer choice.

[Examples/Splice.lean](Examples/Splice.lean) gives a five-role protocol. After nine handshakes,
H chooses between two programs. Here is the control flow, omitting the
program bodies. A pair of labels means the first goes to A and C and the
second to B and D, in role order A, B, C, D.

```text
X = 10/10 → writers   | 11/11 → Z
Z = 12/10 → readers   | 13/11 → Z
  | 14 to A,C → μY. 15 to A,C → X
```

All five roles occur, links have distinct endpoints and the source is closed
and guarded. The enabling check stops at jumps, as in the draft's replacement
of bound variables by end for this check. The computed projections have
distinct actions. The key issue is Figure 2's binder case. The draft policy reads the
printed variable X′ as **any** variable. For B and D the body of μY projects
to the outer variable X. The binder therefore projects to end, and the
choice drops that alternative. Y itself is unused. Rejecting vacuous binders
or preserving outer jumps would change this example.

Follow 11, then 14 and 15, then 10. Globally the jump returns to X and
selects writers. A, C and H follow that path. B and D are still at Z, where
10 means readers. [Examples/Failures.lean](Examples/Failures.lean) checks two mismatches.

| Direction | Common prefix and unmatched event |
| --- | --- |
| Global to endpoints | A sends 6 to D and 1 to B. The global history permits B to receive 1. Its endpoint expects to send 6 to C first. |
| Endpoints to global | Immediately after the final broadcast, B can send 6 to C. No shared route permits that event there. |

Both fail at every positive capacity and without a bound. Even at capacity
one the projected system is safe and satisfies progress. [Analysis/Search.lean](Analysis/Search.lean)
checks route witnesses and exclusions with opposite defaults at the search
limit. Exhaustion alone establishes neither answer.

## Why the capacity matters

[Analysis/Obstruction.lean](Analysis/Obstruction.lean) checks a transition table of 1,968
states at capacity one. [Table.verified](Analysis/Certificate.lean) proves the initial
state is covered, all legal successors are covered, and the safety and
progress checks suffice. The table generator need not be trusted.
[Analysis/Stable.lean](Analysis/Stable.lean) also proves that from every reachable state one
execution can empty all queues together, allowing disconnected directions.

After the same final broadcast, deliver 6 from A to D and B to C. Send 1
along A→B, B→C, C→D and D→A without receiving. At capacity two, A→B
and C→D can each send 2 as well. Now A and C await acknowledgements,
B and D await flags, and H has finished. No step is possible. Capacity one
blocks those second sends. `stuckTrace` checks the entire 43-event execution
at capacity two and without a bound.

This refutes the implication under the draft policy. Relating it to
[Theorem 1 of the extended draft](https://www.doc.ic.ac.uk/~rhu/scribble/fase17-long-draft.pdf#page=9)
depends on the binder reading above and the scope of the sender restriction
in eventual reception. Joint drainage and per-channel sender silence are
proved separately. We do not require a single draining run on which every
sender is silent. These results make no claim about the Scribble implementation.

Lean checks the general proofs, the projection results and the finite
counterexample traces using only standard axioms. The 1,968-state table
checks in [Obstruction](Analysis/Obstruction.lean) and [Stable](Analysis/Stable.lean) use
`native_decide` and therefore also trust Lean's native compiler.
Run `lake build`, then inspect the dependencies in Lean.

```lean
import Mpst.Connection
open Mpst.Connection
#print axioms Choreography.of_projection
#print axioms Choreography.projected_correspondence
#print axioms Choreography.verifiedCompile_isSome
#print axioms Choreography.correspondence_iff
#print axioms Choreography.linear_correspondence
#print axioms Choreography.periodic_correspondence
#print axioms Prompt.lift
#print axioms NoOverflow.lift
#print axioms Check.Table.unbounded
#print axioms Splice.rejected
#print axioms Splice.projected
#print axioms Splice.unbounded
#print axioms Splice.separation
#print axioms Splice.unbounded_separation
#print axioms Splice.counterexample
```
