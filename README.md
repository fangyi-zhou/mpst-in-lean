# Multiparty session types in Lean

A Lean 4 toolchain for parsing Scribble, lowering it to multiparty session
types, projecting recursive endpoints, and compiling them to communicating
finite-state machines (CFSMs). The repository also formalizes a typed endpoint
process calculus and its asynchronous FIFO semantics.

To read the proofs, start with the [module guide](Mpst/README.md#how-to-find-a-proof)
or the [Chapter 3 refinement proofs](Mpst/Refinement/README.md#reading-the-recursive-proofs).

## Quick start

Use the Lean toolchain pinned in [lean-toolchain](lean-toolchain). From the
repository root, build the project and inspect the surface AST and global type
of the recursive Quote protocol.

```sh
lake build
lake exe mpst parse examples/RecursiveQuote/Quote.scr
lake exe mpst lower examples/RecursiveQuote/Quote.scr
```

Get the projected endpoints and CFSMs as JSON.

```sh
lake exe mpst project examples/RecursiveQuote/Quote.scr
lake exe mpst cfsm examples/RecursiveQuote/Quote.scr
```

Both commands use full merge by default and accept `--plain` before the filename.
They return an array of protocols in source order, with one endpoint or machine
per declared role. Projection uses compact JSON for deeply nested local types.
Its `var` nodes use zero-based de Bruijn indices. The `lower` command prints the scoped Lean
constructors directly. Each machine includes its state count, initial
state, and transitions with source, target, direction, peer, label, and payload
sorts. State IDs are zero-based and local to each machine. Errors go to stderr
with a nonzero exit status.

## Lean API

Import `Mpst` to use the classical pipeline. For an entire document,
`Mpst.Scribble.projectSource` returns projected protocols and
`Mpst.Scribble.compileSource` returns compiled networks. Look up a role with
`projected.endpoint? "Buyer"` or `compiled.machine? "Buyer"`.

For proofs, use `p.compile .full` on a call-free declaration and retain the
certificate. The [Scribble guide](Mpst/Scribble/README.md) covers
[accepted syntax](Mpst/Scribble/README.md#from-scribble-to-cfsms),
[auxiliary protocols](Mpst/Scribble/README.md#auxiliary-protocols-and-calls)
and [the API](Mpst/Scribble/README.md#lean-api).

## Dialects

Each document may declare one dialect before its first token. Unmarked
documents use classical MPST. The lexer recognises the two extension
pragmas, but the classical parser rejects them. Construct those protocols
directly in Lean.

| Dialect | Lean import | Results and limits |
| --- | --- | --- |
| `(*# Classical #*)` | `Mpst` | [Finite FIFO trace equality](Mpst/Scribble/README.md#asynchronous-scribble-correspondence) from successfully compiled, expanded Scribble to CFSMs. |
| `(*# CrashStop #*)` | `Mpst.CrashStop.Sync`, `Mpst.CrashStop.Async` | [Safety and liveness](Mpst/CrashStop/README.md) and the [pending-send rule and repair](Mpst/CrashStop/PENDING.md). |
| `(*# Connection #*)` | `Mpst.Connection` | [Two-way step correspondence](Mpst/Connection/README.md#correspondence-from-projection) for every successful projection and [unbounded validation](Mpst/Connection/README.md#allowing-unbounded-queues) under a ready-receiver condition. The default compiler rejects the [draft-policy counterexample](Mpst/Connection/README.md#a-hidden-jump-breaks-both-directions). |

The Lean-only [refinement theory](Mpst/Refinement/README.md) covers
parameterised recursion, silent projection and synchronous type safety.
See the [theory guide](Mpst/README.md) for projection, subtyping, processes,
association, compilation and the precise hypotheses of each result.

## Examples and tests

Start with [Two Buyer](examples/TwoBuyer/README.md) or
[Recursive Quote](examples/RecursiveQuote/README.md) to compare the source,
AST, global type, projections and machines. The [examples index](examples/README.md)
also covers subtyping counterexamples and both extension dialects.

Run the recursive pipeline walkthrough, check the process example, and run the
regression tests.

```sh
lake env lean --run examples/RecursiveQuote/Walkthrough.lean
lake env lean examples/ProcessRoundTrip/RoundTrip.lean
lake exe mpst-tests
```

## References

The annotated bibliography records the papers behind the parser, semantics,
projection, automata, and process calculus. Development tasks are tracked in
`TODO.md`. [Bibliography](BIBLIOGRAPHY.md) · [Extension design](EXTENSIONS.md) · [TODO](TODO.md)
