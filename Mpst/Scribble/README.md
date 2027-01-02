# Scribble frontend

[Project overview](../../README.md) · [Theory and proofs](../README.md) · [Choice examples](../../examples/ScribbleChoices/README.md)

The classical frontend turns a Scribble document into indexed local types
and CFSMs. Use the [command line](../../README.md#quick-start) to inspect
each stage or the [Lean API](#lean-api) to retain proof certificates.
Run all shell commands from the repository root.

## From Scribble to CFSMs

1. **Parse.** The parser accepts module headers, simple imports, external type
   and signature declarations, global protocols, transfers, choices, recursion,
   auxiliary declarations and `do` calls. It accepts the `protocol` and `global` header
   shorthands from νScr, numeric labels such as `1()`, and names starting
   with digits. Decimal names lose leading zeros, so `01` and `1` denote
   the same label. Syntax errors include line and column.
   [Parser](Syntax/Parser.lean) · [Soundness](Syntax/Soundness.lean)
2. **Lower.** [`Document.expandCalls`](Lowering/Lower.lean) expands
   calls within the document. `resolveProtocol` then scopes names and attaches
   shared continuations.
   The resolved Scribble program has independent synchronous and asynchronous semantics.
   For projection and compilation, [`indexProtocol`](Lowering/Indexed.lean)
   replaces senders, receivers and choosers with indices in declaration order
   immediately after resolution. Normalisation then produces a closed global
   type over `Fin n`. The `lower` command retains the named view for inspection.
   The core uses labelled choices
   `p → q : { ℓᵢ(Sᵢ).Gᵢ }`, termination, and recursion with intrinsically
   scoped de Bruijn variables of type `Fin depth`.
   [Desugaring](Lowering/ScopedDesugaring.lean) · [Core syntax](../Scoped/Syntax/Term.lean)
3. **Project.** `Mpst.Scoped.Global.project` uses plain merge, requiring
   identical continuations for a role outside the choice channel.
   `projectFull` preserves send menus and unions compatible receive menus,
   merging the continuations of shared labels. It computes a greatest lower
   bound under half subtyping, as in Zhou's MPSTMerge development. Both
   projectors support guarded recursion.
   [Plain projection](../Scoped/Projection/Plain.lean) · [Full projection](../Scoped/Projection/Full.lean) · [MPSTMerge citation](../../BIBLIOGRAPHY.md#subtyping-merge-and-expressiveness)
4. **Compile.** `Mpst.Cfsm.compileLocal` emits a state for each visible choice
   or termination and one edge per alternative. A recursive binder is anchored
   at the next visible state, and its variable compiles to a back edge.
   [CFSM compiler](../Theory/Cfsm/Compiler.lean) · [Correctness](../Theory/Cfsm/Correctness.lean)

The desugaring fragment supports single-receiver transfers and choices whose
branches expose distinct labels from the chooser to the same receiver.
Lowering flattens nested choices and unfolds leading recursion binders until a
message or choice is visible. When a branch starts with a guarded `continue`,
the [graph traversal](Lowering/Lower.lean) follows the jump and reifies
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

The [call expander](Lowering/Calls.lean) looks up declarations across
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

Try `lake exe mpst cfsm examples/Calls.scr` for [both examples](../../examples/Calls.scr).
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
[checked recursive example](../../examples/ScribbleChoices/OutputCompatibility.lean).
The document helpers return the underlying values. The network theorem
`compiled.traces_iff` applies directly to each result.
For a checked result `out` from `p.compile mode`, use
`out.val.named_source_traces_iff out.property.1 trace` to relate a named
Scribble trace to the generated machines. See the [proof guide](#asynchronous-scribble-correspondence).

`projected.locals` stores indexed peers. `projected.endpoint? "Buyer"` returns the scoped local type with named peers.
`compiled.machine? "Buyer"` returns an endpoint with the checked CFSM in
`.machine` and named edges in `.transitions`. Import `Mpst.Scribble.Pipeline.Output`
to serialize either result with `Lean.toJson`.
[Pipeline](Pipeline/Compiler.lean) · [JSON output](Pipeline/Output.lean)

## Asynchronous Scribble correspondence

For a successfully compiled declaration, the resolved Scribble protocol and
its generated FIFO network admit exactly the same finite send and receive
traces. Prefixes may stop while messages are in transit. The theorem covers
plain and full merge, with empty initial queues and unbounded capacity.

### Using the result

Import `Mpst.Scribble.Pipeline.Async`. For the checked result `out` of
`p.compile mode`, use its source certificate `out.property.1`. Choose the
theorem based on the alphabet of the trace you already have.

| Trace | Application | What it relates |
| --- | --- | --- |
| Named Scribble events | `out.val.named_source_traces_iff out.property.1 trace` | A named source run and a machine run with an indexed witness decoding to those names |
| Indexed global events | `out.val.source_traces_iff out.property.1 events` | The decoded names on the left and the same events mapped to CFSM actions on the right |
| CFSM events | `out.val.fifo_traces_iff out.property.1 trace` | A run of the exact machine trace and a source run after recovering names |

The [checked examples](../../examples/ScribbleChoices/Async.lean) parse
[ChoiceRec.scr](../../examples/ScribbleChoices/ChoiceRec.scr) and use both projection
modes. In `Test2`, C can send `m`, take the recursive branch, and send `m`
again before S receives anything. The examples also finish that exchange,
repeat it with roles declared as S, Idle, C, and check the nested loops of
`Test3`. The examples use `native_decide` to check concrete frontend results.
The general theorems do not depend on these computations.

For documents containing `do`, first obtain the public declarations from
`Document.expandCalls`. The theorem starts at an expanded declaration.
`compileSource` returns values without the source certificates, so retain
the result of `Protocol.compile` when relating a network to its source.

### What the source observes

[Surface.Async.Step](Semantics/Async.lean) is defined independently
of the lowering algorithm and target transitions. Resolution has already
scoped recursion variables and attached shared suffixes to fall-through
branches. The source retains its binary choice tree. Each event records
direction, sender, receiver, label and ordered payload sorts. The subject is
the sender for a send and the receiver for a receive.

| Source form | Visible rule |
| --- | --- |
| Ready transfer A to B | A sends and leaves the transfer pending. A continuation event may pass it if its subject is neither A nor B. |
| Pending transfer A to B | B receives the exact message. Until then every continuation event with subject other than B may pass. |
| Choice at A | A send by A selects a branch. An event with another subject must step both branches, retaining both residuals. |
| Recursion | A visible step of the capture-avoiding unfolding is a step of the binder. There is no unfolding event. |

For example, C may send **to B** under a ready A-to-B transfer. The subject
of that send is C. Its receive by B cannot pass the earlier transfer.
A ping from C to D in just one branch cannot decide a choice at A.

### Proof structure

1. [Translation and residuals](Semantics/Translation.lean).
   `Related.seed` admits either successful translation certificate.
   `Related.view` exposes the next finite layer. Structural translation can
   keep paired binders, so their bodies are unfolded only when inspecting a
   step. Graph translation uses `Corresponds.view` and its finite frontier.
   The two sides can expose different numbers of binders. Initialisation
   commutes with renaming, substitution and unfolding for arbitrary role types.
2. [Menus](Semantics/Menu.lean). `Offer` relates the binary
   choice to the concatenated menu. A chosen transfer retains its position
   and its current continuation in `View.sent`. Joining on the right shifts
   the position by the left menu's width. Passing an unresolved choice steps
   all continuations. Passing a pending choice steps only the selected one.
3. [Bisimulation](Semantics/Correspondence.lean).
   `Related.forward` and `Related.backward` match a single event in either
   direction and preserve the relation. The backward proof uses mutual
   induction over `Step`, `StepAll` and `StepAt`. Lifting to finite runs gives
   `Translation.async_traces_iff` and `lowerProtocol_surface_async_trace_iff`.
   This result requires successful lowering alone.
4. [Numbering](Semantics/IndexedAsync.lean). `RoleTable.NumbersAsync`
   relates both ready and pending transfers. Event injectivity identifies the
   events reconstructed from the two arms of a common step.
   `IndexedProtocol.From.index_async_trace` constructs indices for every
   actual named trace. `async_traces_iff` uses the indexed global in the
   existing certificate.
5. [Network](Pipeline/Async.lean). Compose the indexed result
   with [CompiledProtocol.traces_iff](Pipeline/Proofs.lean).
   The network conclusion is finite trace equality. The stronger stepwise
   residual relation above is between Scribble and its lowered global type.

### Relationship to Featherweight Scribble

[Neykova and Yoshida, §3.1 and Figure 3](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf#page=5)
describe separate send and receive events, a transit state, unfolding and
independent actions under prefixes. Lean makes the subject tests and the
choice rule explicit. A chooser's receive cannot commit a branch. A common
independent step leaves the decision unresolved. These are the rules proved
here. The comparison uses the text accompanying Figure 3, without claiming
a rule-for-rule transcription of the figure.

[Sections 4.1–4.2](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf#page=9)
compare finite traces after unfolding and flattening, then translate choices
headed by messages. Our proof requires a certificate for the actual output.
It also handles [guarded jumps at branch heads](../../examples/ScribbleChoices/README.md)
by following a finite graph frontier. The source rules preserve chooser
identity and expose no separate internal decision event.

These results do not establish that normalisation succeeds on every guarded
input, preservation of a separate call-and-return semantics, infinite-trace
correspondence, fairness or correctness of exported JSON.

## Recheck

Run these commands from the repository root.

```sh
lake build
lake exe mpst-tests
rg --files -0 examples -g '*.lean' | xargs -0 -n 1 -P 4 lake env lean
```

The following audit should report only standard Lean axioms.

```lean
import Mpst.Scribble.Pipeline.Async
open Mpst.Scribble
#print axioms Surface.Async.Related.forward
#print axioms Surface.Async.Related.backward
#print axioms RoleTable.NumbersAsync.named
#print axioms RoleTable.NumbersAsync.indexed
#print axioms IndexedProtocol.From.index_async_trace
#print axioms lowerProtocol_surface_async_trace_iff
#print axioms IndexedProtocol.From.async_traces_iff
#print axioms CompiledProtocol.source_traces_iff
#print axioms CompiledProtocol.named_source_traces_iff
#print axioms CompiledProtocol.fifo_traces_iff
```
