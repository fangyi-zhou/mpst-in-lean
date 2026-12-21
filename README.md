# Multiparty session types in Lean

A Lean 4 toolchain for parsing Scribble, lowering it to multiparty session
types, projecting recursive endpoints, and compiling them to communicating
finite-state machines (CFSMs). The repository also formalizes a typed endpoint
process calculus and its asynchronous FIFO semantics.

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
| `(*# Connection #*)` | `Mpst.Connection` | [Two-way step correspondence](Mpst/Connection/README.md#a-sufficient-fragment-for-both-directions) for a certified fragment and a [counterexample](Mpst/Connection/README.md#a-hidden-jump-breaks-both-directions) to unrestricted correspondence and one-bounded validation. |

See the [theory guide](Mpst/README.md) for projection, subtyping, processes,
association, compilation and the precise hypotheses of each result.

## Examples

| Example | What it shows |
| --- | --- |
| [Two Buyer](examples/TwoBuyer/README.md) | Scribble, surface AST, global type, local projections, and three compiled endpoint machines. |
| [Scribble choices](examples/ScribbleChoices/README.md) | Independent actions across choices and guarded jumps through nested loops. |
| [Recursive Quote](examples/RecursiveQuote/README.md) | A request/reply loop, an exit branch, and the resulting CFSM back edges. |
| [Independent loops](examples/IndependentLoops/Proof.lean) | Two disjoint communication pairs can interleave under a shared recursion binder, subject to per-channel FIFO order. |
| [Full merge](examples/FullMerge/README.md) | Checked counterexamples for pruning outputs and for a wider coinductive projection that admits an extra finite prefix. |
| [Recursive process round trip](examples/ProcessRoundTrip/RoundTrip.lean) | A server computes its response from a received value. Lean checks both responses, two successive rounds, and FIFO ordering for messages with the same label and sorts. |
| [Branch-dependent payloads](examples/AsyncAssociation/PayloadBranching.lean) | A worker sends an integer before the controller selects a branch. Lean verifies global correspondence and process liveness. A separate execution checks coercion to a receiver’s rational value. |
| [Control and data](examples/AsyncPreciseness/ControlAndData.lean) | Alternating control labels refute asynchronous subtyping, while every typed replacement preserves fair FIFO liveness. |
| [Nonregular output witness](examples/AsyncPreciseness/NonregularOutput.md) | A Thue–Morse output policy refutes asynchronous subtyping even though every finite-state output policy has a match. |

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
