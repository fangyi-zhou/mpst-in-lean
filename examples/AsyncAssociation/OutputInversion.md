# Output inversion depends on the selected label

Consider the following local types. Each branch ends after its second send,
and `p` and `q` are distinct peers.

```text
S = p!{ a . q!x . end, b . q!y . end }
T = q!{ x . p!a . end, y . p!b . end }
```

The precise asynchronous subtyping judgment `S ≤ₐ T` holds. An
output pruning of `S` selects either `a` or `b`. The corresponding
path of `T` selects `x` or `y` respectively, and the two sends can
be reordered because they have different recipients. Neither type has
inputs, so input pruning preserves every send choice.

There is no reachable send menu in `T` offering both `a` and `b`.
Consequently the output inversion in Lemma 16(1) cannot give a context
with a nonempty set of retained holes that each offer all the initial
labels of `S`. An empty retained set would give no matching send.
For a step that chooses `a`, the matching context retains `x`.
For a step that chooses `b`, it retains `y`.
[Journal manuscript, §5.1](https://arxiv.org/html/2505.17676v4#S5.SS1)

Lean checks the subtyping judgment on scoped local types and proves
the absence of a common send menu at every reachable residual. It also
proves an inversion result for a selected output against any
single-input pruning of the reference, including the legal finite
prefix and the SISO continuation comparison.
[Checked example](OutputInversion.lean) ·
[Inversion theorem](../../Mpst/Scoped/Async/Association/Inversion.lean)

## Recursive branches and finite removal

A finite output context may exist even when keeping every branch that can
supply the selected output would require unfolding the context indefinitely.

```text
S = r!Result . q!Exit . end
T = μt. q!{ Again . t, Exit . r!Result . end }
```

Lean checks that `S ≤ₐ T`. A reference path can take `Exit` immediately,
so it can match the anticipated `Result` and the remaining `Exit`.
The `Again` branch can also reach `Result`, by taking `Exit` on a subsequent
iteration. Keeping all branches that can supply `Result` would retain
`Again` at every unfolding, so Lean proves that no finite cut with that
retention condition exists.

Lean also checks a finite cut that keeps only `Exit`. The history of any
path taking `Again` records `Again` as its first output to `q`. Every
single-output pruning of the continuation of `S` starts its stream to `q`
with `Exit`, so the two FIFO label prefixes cannot agree. The cancellation
theorem uses this incompatibility to prove subtyping after the send.
[Checked example](SendContext.lean) ·
[Continuation-sensitive cancellation](../../Mpst/Scoped/Async/Association/Send/Context.lean)

The recursive example also admits a bound of two on the length of the
tested prefix, including `Result`. No match fits within one position.
With two positions, `Exit` can precede `Result`, while taking `Again`
leaves too little room for both. In general, a common bound across all
SO/SI pruning pairs yields a finite cancellation and subtyping of the
sender continuation. The compactness proof derives one bound from
subtyping for label-deterministic endpoints. If every bound failed, a
sequence of failing pruning pairs would have a limit pair. Replay of a
match for that pair gives a bounded match for arbitrarily late members
of the sequence.
[Checked example](SendContext.lean) ·
[Uniform bound](../../Mpst/Scoped/Async/Association/Send/Bounds.lean) ·
[Bounded cancellation](../../Mpst/Scoped/Async/Association/Send/BoundedOutput.lean)

## Lifting branch decisions through a visible global choice

Given cancellation witnesses for the retained branches and rejection
witnesses for discarded branches, `Projects.send_through_visible_ready`
builds a global send and a cancellation witness for its projected sender.
The checked output example advances `Result` through the `Exit` branch of
an earlier output choice and discards `Quit`. The checked input example
advances `Result` through both branches and keeps the sender's original
local input order when it differs from global order.
[Checked examples](SendContext.lean) ·
[Visible-choice lifting](../../Mpst/Scoped/Async/Association/Send/Choice.lean)

## Lifting a cancellation through a hidden global choice

For a role outside an earlier communication, projection merges the
endpoint trees from its branches. A cancellation at that merged endpoint
restricts to every operand. At an input, the restricted cancellation uses
only the operand's offered labels. At an earlier output, it uses the same
retained labels as the original cancellation. After advancing every global
branch, the residual operands merge into a projection that lies above the
cancelled endpoint under half subtyping. The discarded-output rejection
proof belongs to the original cancellation, where it is used to prove
residual asynchronous subtyping.
[Checked examples](SendContext.lean) ·
[Hidden-choice lifting](../../Mpst/Scoped/Async/Association/Send/Merge.lean)

## Nested choices and residual association

A finite cancellation has one height bound for all retained branches.
Restricting a cancellation to a merge operand preserves that bound.
`Projects.send_of_cancellation` decreases it at visible choices and uses
participant depth at hidden choices and pending messages that contribute no
local action at the sender. The checked example sends `Result` past a
pending message, a hidden choice, and a visible input choice in sequence.
`AssociatedContext.send_complete` obtains the cancellation from
subtyping and preserves association of the whole context after the
matched send.
[Checked example](SendContext.lean) ·
[Nested lifting](../../Mpst/Scoped/Async/Association/Send/Lifting.lean) ·
[Association completeness](../../Mpst/Scoped/Async/Association/Completeness.lean)
