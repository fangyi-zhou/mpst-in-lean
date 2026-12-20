# Explicit connections

Import `Mpst.Connection` for the theory and `Mpst.Comparison.Connection`
for the classical comparison. The dialect marker is `(*# Connection #*)`.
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
```

## From global syntax to sessions

The source is Hu and Yoshida, [Explicit Connection Actions in Multiparty
Session Types](https://www.doc.ic.ac.uk/~rhu/scribble/fase17-long-draft.pdf#page=7),
FASE 2017, extended draft.

* [Projection](Projection.lean) puts each Figure 2 interaction on an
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
* `compile_iff` characterises successful compilation by the source checks
  and each role's computed projection. `project_valid` proves guardedness
  and distinct local actions. [Validation.lean](../../examples/Connection/Validation.lean)
  shows that successfully projecting an initial data transfer can still
  leave an unconnected receiver. Safety requires a separate argument.

## Observations and queues

[Session steps](Semantics.lean) implement Figure 3 over role-indexed
transition systems. [LocalStep](Projection.lean) instantiates those systems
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

[Independent.commute](Independence.lean) swaps adjacent steps with disjoint
subjects and disjoint accessed directions while preserving the final state.
This is a sufficient independence criterion. The [CFSM comparison](../Comparison/Connection.lean)
uses an explicitly connected starting state. `data_iff`, `embed_run` and
`reflect_run` give step and finite data-run correspondence at unlimited
capacity. The ordinary connection initial state has every link disconnected.

## Safety, progress and capacity

[Safety](Safety.lean) covers §3.2's reception, connection, disconnect,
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
capacity means unbounded. [NoOverflow.lift](Capacity.lean) applies to any
endpoint system. At every bounded reachable state each offered send with
both directions connected must have space. Under that hypothesis every
unbounded run replays with the same events and states at the chosen bound.
Bounded safety and progress then transfer.

[loop_verified](../../examples/Connection/Reconnect.lean) combines actual
projection, closure of a seven-state invariant at capacity one, the
no-overflow proof, and the lifting theorem. The invariant is a Lean proof,
not an automatic state-space search. **The general FASE Theorem 1 remains
open.** Its hypotheses do not include our capacity certificate. A protocol
that can send two messages in a row before the receiver reads the first
can fail that certificate at capacity one even when it is safe.
