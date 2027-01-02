# Payload subsorting across global branches

Theorem 11 can fail even when the typing context contains exactly the roles
of the global type. Take a ground subsorting preorder with distinct sorts
`int <: real` and the following finite protocol.

```text
A → P {
  L(int). A → B: L(int). P → B: Result(int). end,
  R(int). A → B: R(int). P → B: Result(real). end
}
```

Role `B` learns the branch from `A` before receiving `Result`, so its
two projections merge on the distinct receive labels `L` and `R`.
Role `P`'s projection and its optimized local type are as follows.

```text
Projected   A?{ L(int). B!Result(int). end, R(int). B!Result(real). end }
Optimized   B!Result(int). A?{ L(int). end, R(int). end }
```

The optimized endpoint is an asynchronous subtype. Each single-input
pruning of the projection selects either `L` or `R`. The optimized
output can cross that input, and `int` subsorts both declared output
payloads. The other endpoints are unchanged and all queues start empty.
The context can therefore send `Result(int)` immediately.
[Journal manuscript, Definitions 4–6 and 9](https://arxiv.org/html/2505.17676v4)

The only global rule that could advance `P`'s send under the first
unresolved choice is GR-Ctx-I. It requires one identical transition label
in every branch. The left branch can send `Result(int)` and the right
branch can send `Result(real)`. Because `P` is the receiver of the
outer choice, the sender's branch-discarding rule does not apply.
Definition 6 can compare the local label with either global label, but
Definition 7 derives neither label from the whole global type.
[Journal manuscript, Definition 7 and Theorem 11](https://arxiv.org/html/2505.17676v4)

Lean proves well-formedness, all three projections, the worker's subtyping
judgment, association with the idle-entry condition, and the local step.
It then rules out every matching global step, before any residual
association obligation arises. [Checked counterexample](PayloadBranching.lean)

## Variance-aware global sends

The Lean variant `SubsortedStep` lets a global send carry an actual
payload that subsorts the declared payload at the selected branch.
The surrounding rules still require one event across all retained
branches. Every pending continuation records that same actual payload,
so the existing FIFO projection and count proofs apply. With equality
payloads the variant gives exactly the journal's original transitions.

For this example, both branches now admit `Result(int)`. The repaired
global step enqueues that payload once, and the resulting global type is
associated with the residual context. In the right branch, `B`'s
endpoint still accepts `real`, a valid contravariant refinement of the
projected receive of `int`. The example uses the general Lean theorem
that asynchronous subtyping is preserved when the reference endpoint is
widened structurally with payload variance.
[Variance-aware step](../../Mpst/Scoped/Async/Association/Step.lean) ·
[Checked matching step and residual](PayloadBranching.lean)

The general completeness theorem derives a matching global transition
from a context step and preserves residual association. The send proof
uses the selected output of the optimized endpoint, its subtype witness
and the projections of the global protocol.
[Lean send matching](../../Mpst/Scoped/Async/Association/Send/Step.lean) ·
[Lean completeness of association](../../Mpst/Scoped/Async/Association/Completeness.lean) ·
[Instantiation with both payload sorts](PayloadBranching.lean)

The general receiver projection theorem also applies directly to the
executable projection of this protocol. It rebuilds the receiver's hidden
full merge across both retained branches using the actual payload.
[Checked receiver projection](PayloadBranching.lean)

## Two pending messages on the same FIFO

A second checked example sends `Result(int)` while an earlier
`Result(real)` remains pending on the same channel. The receiver's
projection keeps the first input at `real` and uses `int` for the second.
The edit is indexed by the incoming FIFO length, so the two messages can
have the same label.
The sender queue of every residual projection has `Result(real)` before
`Result(int)` on this FIFO, as checked by `anticipated_send_appends_to_nonempty_sender_fifo`.
[Checked examples](PayloadBranching.lean) ·
[Receiver projection through a pending prefix](../../Mpst/Scoped/Async/Association/Receive/ReceiverSend.lean) ·
[Sender FIFO transport](../../Mpst/Scoped/Async/Association/Projection/Definition.lean)

## Concrete processes and value coercion

The process examples interpret `int` as Lean `Int` and `real` as Lean
`Rat`. The receiving process uses a supplied ground coercion to convert
an integer into a rational value. The concrete FIFO removes the integer
message, and the continuation receives the rational value. Lean checks
that sending and receiving the value 7 preserves top-down typing.

The branching example also has a typed process network, with the worker
implementing `workerImpl` and the controller committing to `R`. The
anticipated integer send is matched by a global transition that preserves
association. Session fidelity gives a process step whenever the global
state can step. Both example networks satisfy fair process liveness.
[Checked processes](PayloadBranching.lean) ·
[Variance-aware process semantics](../../Mpst/Process/Async/Variance.lean) ·
[Top-down process proofs](../../Mpst/Process/Async/Preciseness/TopDownVariance.lean)
