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
lake exe mpst parse examples/Quote.scr
lake exe mpst lower examples/Quote.scr
```

Projection and compilation are Lean APIs. Run the Quote walkthrough to see the
lowered protocol, recursive endpoint types, and compiled machines together.

```sh
lake env lean --run examples/RecursiveQuote/Walkthrough.lean
lake exe mpst-tests
```

## From Scribble to CFSMs

1. **Parse.** The parser accepts module headers, simple imports, external type
   and signature declarations, global protocols, transfers, choices, recursion,
   and simple subprotocol calls. It accepts the `protocol` and `global` header
   shorthands from νScr and reports syntax errors with line and column.
   [Parser](Mpst/Scribble/Parser.lean)
2. **Lower.** Desugaring resolves names and threads continuations before producing
   a closed `Mpst.Scoped.Global … 0`. The core uses labelled choices
   `p → q : { ℓᵢ(Sᵢ).Gᵢ }`, termination, and recursion with intrinsically
   scoped de Bruijn variables of type `Fin depth`.
   [Desugaring](Mpst/Scribble/ScopedDesugaring.lean) · [Core syntax](Mpst/Scoped.lean)
3. **Project.** `Mpst.Scoped.Global.project` uses plain merge, requiring
   identical continuations for a role outside the choice channel.
   `projectFull` preserves send menus and unions compatible receive menus,
   merging the continuations of shared labels. It computes a greatest lower
   bound under half subtyping, as in Zhou's MPSTMerge development. Both
   projectors support guarded recursion.
   [Plain projection](Mpst/Scoped/Projection.lean) · [Full projection](Mpst/Scoped/FullProjection.lean) · [MPSTMerge citation](BIBLIOGRAPHY.md#subtyping-merge-and-expressiveness)
4. **Compile.** `Mpst.Cfsm.compileLocal` emits a state for each visible choice
   or termination and one edge per alternative. A recursive binder is anchored
   at the next visible state, and its variable compiles to a back edge.
   [CFSM compiler](Mpst/Theory/CompileCfsm.lean)

The desugaring fragment supports single-receiver transfers and choices whose
branches immediately send distinct labels from the chooser to the same receiver.
Branches that reach the end of a choice share its following continuation.
Recursive blocks must be in tail position, and `continue` must end its block
and refer to a guarded binder. Payload sorts are opaque names. Imports, external
signatures, subprotocol calls, multicast, and other choice shapes are outside
this fragment.

## Verified results

| Layer | Lean result |
| --- | --- |
| Scribble frontend | `parse_sound` connects successful source parsing to the lexical and syntactic grammars. `lowerProtocol_scoped_trace_iff` gives exact finite synchronous trace correspondence between scoped Scribble control and the core. [Parser](Mpst/Scribble/Parser.lean) · [Desugaring](Mpst/Scribble/ScopedDesugaring.lean) |
| Synchronous core | Renaming and substitution preserve scoped steps. On recursion-free types, `projection_step_iff` matches atomic global steps with local rendezvous and relates their residuals. [Scoped reduction](Mpst/Scoped/Reduction.lean) · [Projection](Mpst/Scoped/Projection.lean) |
| Asynchronous core | Send and receive are distinct events. The global semantics records pending selections, and runtime projection relates them to local types with directed FIFO queues. Forward and backward simulation preserve the relation on residual configurations. [Global semantics](Mpst/Scoped/Async.lean) · [Queue projection](Mpst/Scoped/AsyncQueueProjection.lean) · [Trace correspondence](Mpst/Scoped/AsyncCompleteness.lean) |
| CFSM compilation | `compileLocal_bisimulation` matches a compiled machine to its local type, including recursive back edges. `compiled_traces_iff` and `full_compiled_traces_iff` give exact finite send/receive trace correspondence between a closed global type and its successfully projected and compiled machines, starting with empty, unbounded FIFO queues. [Compiler proof](Mpst/Theory/CompileCfsm.lean) · [Network theorems](Mpst/Scoped/CompiledTraces.lean) |
| Endpoint processes | `Step.preservation` and `Configuration.step_preservation` cover endpoint and network steps. After erasing values to sorts, every finite process run is admitted by its global type and compiled CFSM network under the projection, typing, and compilation hypotheses. [Typing](Mpst/Process/Typing.lean) · [FIFO network](Mpst/Process/Network.lean) · [Conformance](Mpst/Process/Conformance.lean) |

The repository also contains the port of the recursion-free synchronous Agda
fragment and its synchronous automaton correspondence. The ICALP 2013 development
formalizes basic machines and multiparty compatibility and verifies FIFO
executions of internal alternations. Synthesis and the compatibility
characterization remain open in this formalization.
[Agda fragment](Mpst/Theory/Linear.lean) · [Synchronous automata](Mpst/Theory/Cfsm.lean) · [Compatibility](Mpst/Theory/Compatibility.lean)

## Endpoint processes

Write processes directly in Lean with `Mpst.Process.Proc`. A send chooses one
label and provides values of the declared payload sorts. A receive offers the
whole menu, with a Lean continuation for each label that can use the received
values. Conditionals choose between programs at the same local type.
`Mpst.Process.Endpoint` packages a closed process with its local typing
derivation. [Process syntax](Mpst/Process/Syntax.lean) · [Typing](Mpst/Process/Typing.lean)

## Examples

| Example | What it shows |
| --- | --- |
| [Two Buyer](examples/TwoBuyer/README.md) | Scribble, surface AST, global type, local projections, and three compiled endpoint machines. |
| [Recursive Quote](examples/RecursiveQuote/README.md) | A request/reply loop, an exit branch, and the resulting CFSM back edges. |
| [Independent loops](examples/IndependentLoops/Proof.lean) | Two disjoint communication pairs can interleave under a shared recursion binder, subject to per-channel FIFO order. |
| [Full merge](examples/FullMerge/README.md) | Checked counterexamples for pruning outputs and for a wider coinductive projection that admits an extra finite prefix. |
| [Recursive process round trip](examples/ProcessRoundTrip/RoundTrip.lean) | A server computes its response from a received value. Lean checks both responses, two successive rounds, and FIFO ordering for messages with the same label and sorts. |

Check the process example with `lake env lean examples/ProcessRoundTrip/RoundTrip.lean`.

## References

The annotated bibliography records the papers behind the parser, semantics,
projection, automata, and process calculus. Development tasks are tracked in
`TODO.md`. [Bibliography](BIBLIOGRAPHY.md) · [TODO](TODO.md)
