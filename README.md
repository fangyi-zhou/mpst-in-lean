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
per declared role. The projection uses compact JSON to avoid excessive indentation of deeply nested
local type trees. Its `var` nodes
use zero-based de Bruijn indices. The `lower` command prints the scoped Lean
constructors directly. Each machine includes its state count, initial
state, and transitions with source, target, direction, peer, label, and payload
sorts. State IDs are zero-based and local to each machine. Errors go to stderr
with a nonzero exit status.

## Dialects

Unmarked Scribble and `(*# Classical #*)` select classical MPST. A file may
declare one dialect before the first token. The lexer recognises
`(*# CrashStop #*)` and `(*# Connection #*)`. The classical pipeline rejects
both explicitly. Use the Lean modules below to construct extension protocols.

For [explicit connections](Mpst/Connection/README.md), import `Mpst.Connection`.
The [reconnect example](examples/Connection/Reconnect.lean) projects a recursive
protocol and proves safety and progress with unbounded queues. The
[travel example](examples/Connection/Travel.lean) has an optional supplier
that stays inactive until a matching handshake. Both directions of
[operational correspondence](Mpst/Connection/README.md#global-and-endpoint-correspondence)
hold for finite sequences, periodic loops and a [fragment with informed
recursive choices](Mpst/Connection/README.md#a-sufficient-fragment-for-both-directions).
A [recursive counterexample](Mpst/Connection/README.md#a-hidden-jump-breaks-both-directions)
breaks both directions and the general lifting of one-bounded validation.

For synchronous crash-stop sessions, import `Mpst.CrashStop.Sync` directly
in Lean. The [checked Ping example](examples/CrashStop/Ping.lean) proves
safety with a recovery branch and gives a counterexample without it.
For buffered sessions, import `Mpst.CrashStop.Async`. The
[stream example](examples/CrashStop/Buffered.lean) shows why a receiver
must drain earlier messages before detecting a crash.
The [multiparty example](examples/CrashStop/General.lean) covers recursive
projection, merged inputs and typed processes. A [checked counterexample](Mpst/CrashStop/PENDING.md)
limits the general correspondence claim for the published pending-send rule.
The [committed repair](Mpst/CrashStop/Async/Correspondence.lean) proves
same-action forward simulation and a common step whenever the global state
can reduce. [Checked projections](Mpst/CrashStop/Async/Guarantees.lean) are
safe, deadlock-free and live under the stated fairness assumptions.
See [scope and proof statements](Mpst/CrashStop/README.md).

## From Scribble to CFSMs

1. **Parse.** The parser accepts module headers, simple imports, external type
   and signature declarations, global protocols, transfers, choices, recursion,
   auxiliary declarations and `do` calls. It accepts the `protocol` and `global` header
   shorthands from νScr, numeric labels such as `1()`, and names starting
   with digits. Decimal names lose leading zeros, so `01` and `1` denote
   the same label. Syntax errors include line and column.
   [Parser](Mpst/Scribble/Parser.lean)
2. **Lower.** [`Document.expandCalls`](Mpst/Scribble/Lower.lean) expands
   calls within the document. `resolveProtocol` then scopes names and attaches
   shared continuations.
   The resolved Scribble program has independent synchronous and asynchronous semantics.
   For projection and compilation, [`indexProtocol`](Mpst/Scribble/Indexed.lean)
   replaces senders, receivers and choosers with indices in declaration order
   immediately after resolution. Normalisation then produces a closed global
   type over `Fin n`. The `lower` command retains the named view for inspection.
   The core uses labelled choices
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
branches expose distinct labels from the chooser to the same receiver.
Lowering flattens nested choices and unfolds leading recursion binders until a
message or choice is visible. When a branch starts with a guarded `continue`,
the [graph traversal](Mpst/Scribble/Lower.lean) follows the jump and reifies
repeated states as scoped back edges. It rejects duplicate labels even when
the branches share a prefix.
Branches that reach the end of a choice share its following continuation.
Recursive blocks must be in tail position, and `continue` must end its block
and refer to a guarded binder. Payload sorts are opaque names. Imports, external
signatures, multicast and other choice shapes are outside this fragment.

### Auxiliary protocols and calls

```scribble
global protocol PingPong(role A, role B) {
  do Turn(A, B);
}
aux global protocol Turn(role X, role Y) {
  ping() from X to Y;
  do Turn(Y, X);
}
```

The [call expander](Mpst/Scribble/Calls.lean) looks up declarations across
the whole document, including forward references. Both public and auxiliary
protocols can be called. Only public declarations produce results. The
arguments must be distinct declared roles and match the formal arity.
Substitution is simultaneous and each invocation has its own recursion scope.

A recursive call becomes a jump when the same protocol and ordered arguments
recur on the current path. In this example the second invocation reverses
the channel. The third returns to the first, giving the loop
`μt. A → B : ping. B → A : ping. t`. Mutual tail recursion works the same way.
A helper can return to a caller's suffix on its normal exits. A cycle that
would accumulate pending continuations is rejected. Explicit `rec` blocks
must still end their source sequence. Qualified imports and nested protocol
declarations remain unsupported.

Try `lake exe mpst cfsm examples/Calls.scr` for [both examples](examples/Calls.scr).
The parser soundness proof covers the modifier and call syntax. The semantic
correspondence theorems start from the expanded declaration. The call
expansion itself has no separate semantics-preservation proof yet.

## Lean API

Import `Mpst` and call `Mpst.Scribble.projectSource` or
`Mpst.Scribble.compileSource` with a Scribble document. Both return an
`Except PipelineError` that distinguishes parse, lowering, projection, and
compilation failures. For a lowered protocol, call
`protocol.project` followed by `projected.compile`. Pass `.plain` to the
projector to select plain merge.

For a document containing calls, obtain the public declarations with
`document.expandCalls` first. A single declaration has no access to its
siblings. For a call-free declaration `p`, `p.compile .full` returns a checked result
whose `.val` contains the role table, indexed global type, indexed locals and
owner-indexed CFSM network. Its `.property.1` links the global type to `p`
and `.property.2` records the selected projection mode. See the
[checked recursive example](examples/ScribbleChoices/OutputCompatibility.lean).
The document helpers return the underlying values. The network theorem
`compiled.traces_iff` applies directly to each result.
For a checked result `out` from `p.compile mode`, use
`out.val.named_source_traces_iff out.property.1 trace` to relate a named
Scribble trace to the generated machines. See the [proof guide](ASYNC_SCRIBBLE.md).

`projected.locals` now stores indexed peers. `projected.endpoint? "Buyer"` returns the scoped local type with named peers.
`compiled.machine? "Buyer"` returns an endpoint with the checked CFSM in
`.machine` and named edges in `.transitions`. Import `Mpst.Scribble.Output`
to serialize either result with `Lean.toJson`.
[Pipeline](Mpst/Scribble/Pipeline.lean) · [JSON output](Mpst/Scribble/Output.lean)

## Verified results

| Layer | Lean result |
| --- | --- |
| Scribble frontend | `parse_sound` connects successful source parsing to the lexical and syntactic grammars. `lowerProtocol_translates` gives a synchronous bisimulation between resolved Scribble before choice normalisation and the generated global type. `lowerProtocol_surface_trace_iff` gives equality of finite traces whenever lowering succeeds. [Surface semantics and proof](Mpst/Scribble/Surface.lean) · [Graph certificates](Mpst/Scribble/Graph.lean) · [Lowering](Mpst/Scribble/Lower.lean) · [Parser](Mpst/Scribble/Parser.lean) · [Desugaring](Mpst/Scribble/ScopedDesugaring.lean) |
| Role numbering | `RoleTable.Numbers.named` and `indexed` match synchronous source steps in both directions. `IndexedProtocol.From.traces_iff` relates named source traces to the indexed global. `ProjectedProtocol.endpoint_roundtrip` and `CompiledProtocol.machine_lookup` check the named API views. [Numbering](Mpst/Scribble/Indexed.lean) · [Pipeline proofs](Mpst/Scribble/PipelineProofs.lean) |
| Synchronous core | Renaming and substitution preserve scoped steps. On recursion-free types, `projection_step_iff` matches atomic global steps with local rendezvous and relates their residuals. [Scoped reduction](Mpst/Scoped/Reduction.lean) · [Projection](Mpst/Scoped/Projection.lean) |
| Asynchronous Scribble | `Related.forward` and `Related.backward` preserve each event and relate residuals through direct and graph lowering. `CompiledProtocol.source_traces_iff` gives finite trace equality from resolved source to FIFO network, including pending sends, for both projection modes. [Source](Mpst/Scribble/SurfaceAsync.lean) · [Proof](Mpst/Scribble/SurfaceAsyncCorrespondence.lean) · [Numbering](Mpst/Scribble/IndexedAsync.lean) · [Network](Mpst/Scribble/PipelineAsync.lean) |
| Asynchronous core | Send and receive are distinct events. The global semantics records pending selections, and runtime projection relates them to local types with directed FIFO queues. Forward and backward simulation preserve the relation on residual configurations. [Global semantics](Mpst/Scoped/Async.lean) · [Queue projection](Mpst/Scoped/AsyncQueueProjection.lean) · [Trace correspondence](Mpst/Scoped/AsyncCompleteness.lean) |
| CFSM compilation | `compileLocal_bisimulation` matches a compiled machine to its local type, including recursive back edges. `compiled_traces_iff` and `full_compiled_traces_iff` give exact finite send/receive trace correspondence between a closed global type and its successfully projected and compiled machines, starting with empty, unbounded FIFO queues. [Compiler proof](Mpst/Theory/CompileCfsm.lean) · [Network theorems](Mpst/Scoped/CompiledTraces.lean) |
| Endpoint processes | `Step.preservation` and `Configuration.step_preservation` cover endpoint and network steps. After erasing values to sorts, every finite process run is admitted by its global type and compiled CFSM network under the projection, typing, and compilation hypotheses. [Typing](Mpst/Process/Typing.lean) · [FIFO network](Mpst/Process/Network.lean) · [Conformance](Mpst/Process/Conformance.lean) |
| Synchronous session safety | `TypedWith φ` combines individual process typings with a predicate on the session's endpoints. Subject reduction preserves any reduction-closed invariant. With `SafetyProperty φ`, every reachable receiver listening to a sender accepts its concrete message. Ruling out stuck sessions additionally requires progress. `typeSafe_iff` recovers the original conjunction of communication safety and deadlock-freedom. [Proofs](Mpst/Process/SyncSafety.lean) · [Projection instance](Mpst/Process/SyncProjection.lean) · [Separation examples](Tests.lean) |
| Asynchronous association | Each step of a well-formed associated context has a comparable global step and preserves association. If the global state can step, the context can take a step matched by some global step. The global semantics accounts for payload subsorting, and extra context roles must be idle. Validated associated contexts are safe, deadlock-free and fair-live. [Completeness proof](Mpst/Scoped/AsyncAssociationCompleteness.lean) · [Soundness proof](Mpst/Scoped/AsyncAssociationSoundness.lean) · [Context properties](Mpst/Scoped/AsyncAssociationObservedLiveness.lean) |
| Top-down asynchronous processes | `TopDownTypedWith` combines endpoint typing, association and validation. It guarantees subject reduction, session fidelity and fair liveness with payload variance. Receivers use an explicitly supplied ground-sort coercion on the concrete FIFO head. [Process transitions](Mpst/Process/AsyncVariance.lean) · [Top-down proofs](Mpst/Process/AsyncTopDownVariance.lean) |
| Subtyping | Synchronous subtyping is operationally precise for validated endpoints that address distinct peers. Asynchronous subtyping preserves fair FIFO liveness. The converse fails for the syntax-directed process typing, which can require a program to repeat one send choice at a recursion binder. [Synchronous proof](Mpst/Process/SyncFailure.lean) · [Asynchronous soundness](Mpst/Process/AsyncSafety.lean) · [Completeness counterexample](examples/AsyncPreciseness/ControlAndData.lean) |

The repository also contains the standalone linear synchronous Agda
fragment and its rendezvous automaton correspondence. The ICALP 2013 development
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
`TODO.md`. [Bibliography](BIBLIOGRAPHY.md) · [TODO](TODO.md)
