# Choices before normalisation

Both source semantics run after name resolution. At this point a
choice can still contain another choice, a recursive binder or a jump. Resolution
has already scoped variables, rejected unsupported constructs and attached a
shared suffix to the branches that fall through. Singleton choices denote their
sole branch. Longer lists are grouped to the right.

[Source transitions](../../Mpst/Scribble/Semantics/Surface.lean) ·
[Executable translation](../../Mpst/Scribble/Lowering/Lower.lean) ·
[Checked examples](SurfaceChoices.lean)

## When can a choice be resolved?

```scribble
choice at A {
  yes() from A to B;
  ping() from C to D;
} or {
  no() from A to B;
  ping() from C to D;
}
```

A communication by A can select an alternative. The independent C-to-D
communication can also run first because it can advance both branches.
The residual still offers both labels. If the second branch omits `ping`,
the same early step is impossible. Allowing an arbitrary step of one branch
to resolve the choice would give C control over A's decision.

The proof uses this distinction in both directions. Selection is membership
in the concatenated menu. A commuting step advances every continuation.
Splitting that step at the original menu boundary recovers a step in each
source branch. The proof also relates residuals under recursive unfolding
using capture-avoiding substitution.

## A guarded jump at the head of a branch

The second protocol in νScr's `ChoiceRec.nuscr` has the following shape.

```scribble
rec X {
  m() from C to S;
  choice at C { continue X; } or { fin() from C to S; }
}
```

Write `P = μX. m.(X + fin.end)`. The initial `m` guards the jump. The
source can perform `m, m, fin`. After the initial transfer the decision
state is `P + fin.end`. Following the jump exposes `m` with that same
decision as its continuation. The resulting type, omitting a vacuous outer
binder, is `m.μY.{m.Y, fin.end}`.

There is a syntactic gap in applying the printed rules of *Featherweight
Scribble* here. Under the top-level unfolding described in §4.1, the body
contains no nested choice for flattening to remove. Definition 4.4 therefore
gives `m.(P + fin.end)`. The first alternative now starts with a binder.
The choice clause in Definition 4.7 requires an immediate message in every
alternative. Unfolding the outer binder once has moved the problem inside
the continuation. The example checks the unfolding and the failure of the
immediate-message pattern. This observation concerns the domain of the
printed translation. Trace preservation on its domain is a separate question.

[Featherweight Scribble, §§4.1–4.2](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf)

## From guarded jumps to machines

Run these commands from the repository root for [all three examples](ChoiceRec.scr).

```sh
lake exe mpst lower examples/ScribbleChoices/ChoiceRec.scr
lake exe mpst project examples/ScribbleChoices/ChoiceRec.scr
lake exe mpst cfsm examples/ScribbleChoices/ChoiceRec.scr
lake env lean examples/ScribbleChoices/OutputCompatibility.lean
lake env lean examples/ScribbleChoices/Async.lean
```

The direct compiler keeps the binder layout when possible, as in `Test`.
When a head is blocked, the graph traversal uses closed source residuals as
vertices. It unfolds binders and combines alternatives until it reaches a
transfer on each path. Each fork checks its declared sender, one common
receiver and disjoint labels. Singleton annotations are checked separately.
A repeated vertex on the current path becomes a de Bruijn variable.
The traversal can duplicate a vertex reached along separate paths.

For `Test3`, write A for the outer decision, B for the inner loop and D for
the decision after `end`. Every edge goes from X to Y. A dash means the
label is unavailable.

| State | m1 | m2 | end |
| --- | --- | --- | --- |
| A | A | B | — |
| B | — | — | D |
| D | A | B | D |

In D the two jumps expose A and B, so all three labels are available.
The sender chooses and the receiver offers the dual menu. The tests check
all six edges in both machines for both projection modes.

## What Lean proves

For each successful `lowerProtocol`, `lowerProtocol_translates` gives a
`Translation` witness. Its `forward` and `backward` theorems match each
synchronous step and relate the resulting states. The direct case uses
`Surface.Translates`. The [graph case](../../Mpst/Scribble/Lowering/Graph.lean) uses
`Models.sound` to close the back edges. A finite `Frontier` permits a recursive
hypothesis only after a transfer. Consequently a cycle of structural steps
alone cannot certify a communication.

The observable events are communications. The semantics has no separate
decision event. Factoring `m.x + m.y` into `m.(x + y)` would change the
available actions after `m` when x and y are distinct actions by the chooser.
The compiler rejects the duplicate label.

[Output compatibility](OutputCompatibility.lean) applies
[`typeSafe_of_projectFull`](../../Mpst/Process/Sync/Projection.lean) to
indexed roles. After any synchronous run, a receiver ready on the channel
accepts every output offered there. The concrete example parses `Test2` from
[ChoiceRec.scr](ChoiceRec.scr) and calls `Protocol.compile`. It uses
`native_decide` only to check that the example is present and compiles.
The source trace comparison, output compatibility and FIFO network theorem
use the resulting certificates. The first comparison is synchronous.
The FIFO theorem starts at the indexed global type.

[Async.lean](Async.lean) checks the separate send and receive rules directly
and applies the [end-to-end theorem](../../Mpst/Scribble/Pipeline/Async.lean)
to the named declarations. In `Test2`, two sends of `m` can cross the
recursive back edge before the first receive. Both projection modes admit
that prefix and its completion with `fin`. The tests repeat the exchange
with an idle role between S and C in declaration order.

The [proof guide](../../Mpst/Scribble/README.md#asynchronous-scribble-correspondence) covers both lowering paths.
Completeness of the traversal's source-size bounds remains open.
