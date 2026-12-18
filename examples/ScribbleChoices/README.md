# Choices before normalisation

The synchronous source semantics runs after name resolution. At this point a
choice can still contain another choice, a recursive binder or a jump. Resolution
has already scoped variables, rejected unsupported constructs and attached a
shared suffix to the branches that fall through. Singleton choices denote their
sole branch. Longer lists are grouped to the right.

[Source transitions](../../Mpst/Scribble/Surface.lean) ·
[Executable translation](../../Mpst/Scribble/Lower.lean) ·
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
source can perform `m, m, fin`. Resolving this protocol succeeds even though
our current normaliser cannot expose the jump while compiling the body of X.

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

## What Lean proves

For each successful `lowerProtocol`, `lowerProtocol_translates` relates the
resolved source to the generated global type. `Translates.forward` and
`Translates.backward` match every synchronous step and preserve that relation.
Consequently `lowerProtocol_surface_trace_iff` gives equality of finite traces.
The result is conditional on successful lowering. Completeness of normalisation
and correspondence for the paper's separate send and receive events remain open.
