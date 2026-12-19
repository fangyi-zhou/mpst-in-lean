# Asynchronous Scribble correspondence

For a successfully compiled declaration, the resolved Scribble protocol and
its generated FIFO network admit exactly the same finite send and receive
traces. Prefixes may stop while messages are in transit. The theorem covers
plain and full merge, with empty initial queues and unbounded capacity.

## Using the result

Import `Mpst.Scribble.PipelineAsync`. For the checked result `out` of
`p.compile mode`, use its source certificate `out.property.1`. Choose the
theorem based on the alphabet of the trace you already have.

| Trace | Application | What it relates |
| --- | --- | --- |
| Named Scribble events | `out.val.named_source_traces_iff out.property.1 trace` | A named source run and a machine run with an indexed witness decoding to those names |
| Indexed global events | `out.val.source_traces_iff out.property.1 events` | The decoded names on the left and the same events mapped to CFSM actions on the right |
| CFSM events | `out.val.fifo_traces_iff out.property.1 trace` | A run of the exact machine trace and a source run after recovering names |

The [checked examples](examples/ScribbleChoices/Async.lean) parse
[ChoiceRec.scr](examples/ScribbleChoices/ChoiceRec.scr) and use both projection
modes. In `Test2`, C can send `m`, take the recursive branch, and send `m`
again before S receives anything. The examples also finish that exchange,
repeat it with roles declared as S, Idle, C, and check the nested loops of
`Test3`. The examples use `native_decide` to check concrete frontend results.
The general theorems do not depend on these computations.

For documents containing `do`, first obtain the public declarations from
`Document.expandCalls`. The theorem starts at an expanded declaration.
`compileSource` returns values without the source certificates, so retain
the result of `Protocol.compile` when relating a network to its source.

## What the source observes

[Surface.Async.Step](Mpst/Scribble/SurfaceAsync.lean) is defined independently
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

## Proof structure

1. [Translation and residuals](Mpst/Scribble/SurfaceAsyncTranslation.lean).
   `Related.seed` admits either successful translation certificate.
   `Related.view` exposes the next finite layer. Structural translation can
   keep paired binders, so their bodies are unfolded only when inspecting a
   step. Graph translation uses `Corresponds.view` and its finite frontier.
   The two sides can expose different numbers of binders. Initialisation
   commutes with renaming, substitution and unfolding for arbitrary role types.
2. [Menus](Mpst/Scribble/SurfaceAsyncMenu.lean). `Offer` relates the binary
   choice to the concatenated menu. A chosen transfer retains its position
   and its current continuation in `View.sent`. Joining on the right shifts
   the position by the left menu's width. Passing an unresolved choice steps
   all continuations. Passing a pending choice steps only the selected one.
3. [Bisimulation](Mpst/Scribble/SurfaceAsyncCorrespondence.lean).
   `Related.forward` and `Related.backward` match a single event in either
   direction and preserve the relation. The backward proof uses mutual
   induction over `Step`, `StepAll` and `StepAt`. Lifting to finite runs gives
   `Translation.async_traces_iff` and `lowerProtocol_surface_async_trace_iff`.
   This result requires successful lowering alone.
4. [Numbering](Mpst/Scribble/IndexedAsync.lean). `RoleTable.NumbersAsync`
   relates both ready and pending transfers. Event injectivity identifies the
   events reconstructed from the two arms of a common step.
   `IndexedProtocol.From.index_async_trace` constructs indices for every
   actual named trace. `async_traces_iff` uses the indexed global in the
   existing certificate.
5. [Network](Mpst/Scribble/PipelineAsync.lean). Compose the indexed result
   with [CompiledProtocol.traces_iff](Mpst/Scribble/PipelineProofs.lean).
   The network conclusion is finite trace equality. The stronger stepwise
   residual relation above is between Scribble and its lowered global type.

## Relationship to Featherweight Scribble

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
It also handles [guarded jumps at branch heads](examples/ScribbleChoices/README.md)
by following a finite graph frontier. The source rules preserve chooser
identity and expose no separate internal decision event.

These results do not establish that normalisation succeeds on every guarded
input, preservation of a separate call-and-return semantics, infinite-trace
correspondence, fairness or correctness of exported JSON.

## Recheck

```sh
lake build
lake exe mpst-tests
rg --files -0 examples -g '*.lean' | xargs -0 -n 1 -P 4 lake env lean
```

The following audit should report only standard Lean axioms.

```lean
import Mpst.Scribble.PipelineAsync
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
