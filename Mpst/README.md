# Lean modules and proof guide

[Project overview](../README.md) · [Bibliography](../BIBLIOGRAPHY.md) · [Extension design](../EXTENSIONS.md)

Import `Mpst` for the classical theory. [Mpst.lean](../Mpst.lean) collects the
classical proof modules. The extensions have separate imports and assumptions.

| Area | Starting point |
| --- | --- |
| [Scribble](Scribble/README.md) | Parse and expand calls, index participants and compile with proof certificates. |
| [Scoped types](Scoped/Syntax/Term.lean) | Intrinsically scoped syntax, [plain projection](Scoped/Projection/Plain.lean) and [full merge](Scoped/Projection/Full.lean). |
| [Processes](Process/Core/Syntax.lean) | Endpoint syntax, typing and [network reduction](Process/Core/Network.lean). |
| [Automata](Theory/Cfsm/Compiler.lean) | Local compilation and [multiparty compatibility](Theory/Cfsm/Compatibility.lean). |
| [Refinements](Refinement/README.md) | `Mpst.Refinement` for recursive symbolic [correspondence](Refinement/Runtime/Correspondence.lean), [preservation](Refinement/Runtime/Preservation.lean) and [type safety](Refinement/Runtime/Safety.lean). |
| [Silent projection](Silent/README.md) | `Mpst.Silent` for synchronous [bidirectional correspondence](Silent/Correspondence.lean) with silent bystander choices. |
| [Crash-stop](CrashStop/README.md) | `Mpst.CrashStop.Sync` and `Mpst.CrashStop.Async`. See the [pending-send counterexample and repair](CrashStop/PENDING.md). |
| [Explicit connections](Connection/README.md) | `Mpst.Connection` for projection, FIFO execution and [two-way step correspondence](Connection/Correspondence/Complete.lean). `Mpst.Comparison.Connection` for the [classical comparison](Comparison/Connection.lean). |

## Verified results

| Layer | Lean result |
| --- | --- |
| Scribble frontend | `parse_sound` connects successful source parsing to the lexical and syntactic grammars. `lowerProtocol_translates` gives a synchronous bisimulation between resolved Scribble before choice normalisation and the generated global type. `lowerProtocol_surface_trace_iff` gives equality of finite traces whenever lowering succeeds. [Surface semantics and proof](Scribble/Semantics/Surface.lean) · [Graph certificates](Scribble/Lowering/Graph.lean) · [Lowering](Scribble/Lowering/Lower.lean) · [Parser](Scribble/Syntax/Parser.lean) · [Soundness](Scribble/Syntax/Soundness.lean) · [Desugaring](Scribble/Lowering/ScopedDesugaring.lean) |
| Role numbering | `RoleTable.Numbers.named` and `indexed` match synchronous source steps in both directions. `IndexedProtocol.From.traces_iff` relates named source traces to the indexed global. `ProjectedProtocol.endpoint_roundtrip` and `CompiledProtocol.machine_lookup` check the named API views. [Numbering](Scribble/Lowering/Indexed.lean) · [Pipeline proofs](Scribble/Pipeline/Proofs.lean) |
| Synchronous core | Renaming and substitution preserve scoped steps. On recursion-free types, `projection_step_iff` matches atomic global steps with local rendezvous and relates their residuals. [Scoped reduction](Scoped/Syntax/Reduction.lean) · [Projection](Scoped/Projection/Plain.lean) |
| Asynchronous Scribble | `Related.forward` and `Related.backward` preserve each event and relate residuals through direct and graph lowering. `CompiledProtocol.source_traces_iff` gives finite trace equality from resolved source to FIFO network, including pending sends, for both projection modes. [Source](Scribble/Semantics/Async.lean) · [Proof](Scribble/Semantics/Correspondence.lean) · [Numbering](Scribble/Semantics/IndexedAsync.lean) · [Network](Scribble/Pipeline/Async.lean) |
| Asynchronous core | Send and receive are distinct events. The global semantics records pending selections, and runtime projection relates them to local types with directed FIFO queues. Forward and backward simulation preserve the relation on residual configurations. [Global semantics](Scoped/Async/Semantics.lean) · [Queue projection](Scoped/Async/Projection/Queue.lean) · [Trace correspondence](Scoped/Async/Projection/Completeness.lean) |
| CFSM compilation | `compileLocal_bisimulation` matches a compiled machine to its local type, including recursive back edges. `compiled_traces_iff` and `full_compiled_traces_iff` give exact finite send/receive trace correspondence between a closed global type and its successfully projected and compiled machines, starting with empty, unbounded FIFO queues. [Compiler proof](Theory/Cfsm/Correctness.lean) · [Network theorems](Scoped/Fifo/CompiledTraces.lean) |
| Endpoint processes | `Step.preservation` and `Configuration.step_preservation` cover endpoint and network steps. After erasing values to sorts, every finite process run is admitted by its global type and compiled CFSM network under the projection, typing, and compilation hypotheses. [Typing](Process/Core/Typing.lean) · [FIFO network](Process/Core/Network.lean) · [Conformance](Process/Core/Conformance.lean) |
| Synchronous session safety | `TypedWith φ` combines individual process typings with a predicate on the session's endpoints. Subject reduction preserves any reduction-closed invariant. With `SafetyProperty φ`, every reachable receiver listening to a sender accepts its concrete message. Ruling out stuck sessions additionally requires progress. `typeSafe_iff` recovers the original conjunction of communication safety and deadlock-freedom. [Proofs](Process/Sync/Safety.lean) · [Projection instance](Process/Sync/Projection.lean) · [Separation examples](../MpstTests/Process.lean) |
| Asynchronous association | Each step of a well-formed associated context has a comparable global step and preserves association. If the global state can step, the context can take a step matched by some global step. The global semantics accounts for payload subsorting, and extra context roles must be idle. Validated associated contexts are safe, deadlock-free and fair-live. [Completeness proof](Scoped/Async/Association/Completeness.lean) · [Soundness proof](Scoped/Async/Association/Soundness.lean) · [Context properties](Scoped/Async/Association/Liveness/Observed.lean) |
| Top-down asynchronous processes | `TopDownTypedWith` combines endpoint typing, association and validation. It guarantees subject reduction, session fidelity and fair liveness with payload variance. Receivers use an explicitly supplied ground-sort coercion on the concrete FIFO head. [Process transitions](Process/Async/Variance.lean) · [Top-down proofs](Process/Async/Preciseness/TopDownVariance.lean) |
| Subtyping | Synchronous subtyping is operationally precise for validated endpoints that address distinct peers. Asynchronous subtyping preserves fair FIFO liveness. The converse fails for the syntax-directed process typing, which can require a program to repeat one send choice at a recursion binder. [Synchronous proof](Process/Sync/Failure.lean) · [Asynchronous soundness](Process/Async/Safety.lean) · [Completeness counterexample](../examples/AsyncPreciseness/ControlAndData.lean) |

The Lean port of the linear synchronous fragment from Agda also proves
correspondence with rendezvous automata. The ICALP 2013 development
formalizes basic machines and multiparty compatibility and verifies FIFO
executions of internal alternations. Synthesis and the compatibility
characterization remain open in this formalization.
[Lean port](Theory/Cfsm/Linear.lean) · [Synchronous automata](Theory/Cfsm/Sync.lean) · [Compatibility](Theory/Cfsm/Compatibility.lean)

## Endpoint processes

Write processes directly in Lean with `Mpst.Process.Proc`. A send chooses one
label and provides values of the declared payload sorts. A receive offers the
whole menu, with a Lean continuation for each label that can use the received
values. Conditionals choose between programs at the same local type.
`Mpst.Process.Endpoint` packages a closed process with its local typing
derivation. [Process syntax](Process/Core/Syntax.lean) · [Typing](Process/Core/Typing.lean)
