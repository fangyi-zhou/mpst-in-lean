# Multiparty session types in Lean

The project runs entirely in Lean 4. Scribble source parses to a surface AST.
A separate desugaring pass produces the literature-style global type
`p → q : { ℓᵢ(Sᵢ).Gᵢ }`, with recursion, de Bruijn variables, and termination.
Executable lowering returns a closed `Mpst.Scoped.Global … 0`. A binder
extends the context from `depth` to `depth + 1`, and variables have type
`Fin depth`. The scope-preserving encoding relates to the existing reduction
model through `ScopedControl.erase_encode`.

The [bibliography](BIBLIOGRAPHY.md) records the sources behind the implementation
and proofs.

```sh
lake build
lake exe mpst parse examples/Quote.scr
lake exe mpst lower examples/Quote.scr
```

The parser accepts module headers, simple imports, external type and signature
declarations, global protocols, message transfers, choices, recursion, and
simple subprotocol calls. It accepts the `protocol` and `global` header shorthands
from νScr. It reports line and column for syntax errors.

`Mpst.Scribble.Grammar.document` relates complete token streams to surface
ASTs. It specifies the productions independently of the executable parser,
including the source positions attached to identifiers.
`Mpst.Scribble.parseTokens_sound` proves that successful parses consume the
whole token stream and derive the returned AST, assuming well-formed word
tokens. `Mpst.Scribble.LexicalGrammar.Scan` specifies the source-to-token
relation, including comments, string escapes, and positions.
`Mpst.Scribble.parse_sound` composes lexer and parser soundness into a theorem
about the executable source parser.

Desugaring covers single-receiver transfers and choices whose branches
immediately send distinct labels from the chooser to the same receiver. Choice
suffixes are shared by branches that reach the end of their block. Recursive
blocks must be in tail position, and a `continue` must end its block and refer to
a guarded binder. Payload sorts are opaque names. Imports, external signatures,
calls, multicast, and other choice shapes are outside the desugaring fragment.

`normalizeProtocol` resolves names and threads the continuation through
Scribble blocks. The resulting control syntax retains the distinction between
ordinary transfers and choice. It has its own synchronous reduction.
`Mpst.Scribble.lowerProtocol_scoped_trace_iff` proves that successful desugaring
preserves and reflects finite synchronous traces directly between scoped
source and core terms. Their residuals are closed, and recursion uses
`ScopedControl.encode_unfold` to connect the two scoped unfoldings.

`Mpst.Theory.Synchronous` defines reduction for labelled global choices.
A communication selects an alternative on its channel. A disjoint
communication may pass a choice when it can step in every alternative.
The module proves that the Agda fragment embeds into this reduction.

`Mpst.Scoped.Global.Step` gives native synchronous reduction on indexed terms.
It uses typed unfolding directly. Lean proves that renaming and substitution
preserve steps and that substitution preserves finite runs. The recursive Quote
walkthrough includes proofs of the Request–Offer loop and the Leave exit.

`Mpst.Scoped.Async.Step` is the asynchronous global semantics. Its labels
distinguish send and receive, and a pending interaction remembers the selected
alternative. Before selection, an independent participant can move only when
each alternative permits the event. Once a selection is pending, the selected
continuation can advance while the receiver waits. The rules follow
[Deniélou and Yoshida, Definition 3.2](https://arxiv.org/abs/1304.1902).

`Mpst.Scoped.Async.Configuration.step` combines scoped local types with
directed FIFO queues. An event advances only its subject's type and updates
its channel. Both the global and the local semantics define traces as finite
execution prefixes.

`Mpst.Scoped.Async.QueueProjection` relates residual global terms to FIFO
queues. The projection is unique wherever it exists. Every global run
from an initial type starts with empty queues and projects to the same
queue operations along its trace. The invariant follows
[Zooid, Definition 3.8](https://arxiv.org/abs/2103.10269).

`Mpst.Scoped.Async.ProjectsConfiguration` combines queue projection with
coinductive projection onto scoped endpoint types. A receiver retains the
full receive choice until it consumes the selected message. During that time
the other endpoints project through the selected continuation.
[Zooid, Figure 3b and Definition 3.11](https://arxiv.org/abs/2103.10269).

`Mpst.Scoped.Async.global_local_traces_iff` equates the finite traces of
a global term and a FIFO configuration related by runtime projection.
Both simulations preserve the relation on residual states.
`Mpst.Scoped.Global.project_async` proves that executable plain-merge
projection establishes this relation for both acyclic and recursive
endpoint types.

`Mpst.Scoped.Async.fifo_traces_iff` lifts per-endpoint bisimulations to
equivalence of finite traces in the FIFO product. The proof gives matching
residual controls and identical queues after each trace.

`Mpst.Scoped.Async.compiled_traces_iff` connects the global semantics
directly to the executable projector and compiler. For every closed
protocol whose endpoints project and compile successfully, the global
type and compiled CFSM network admit exactly the same finite prefixes of
send and receive events. The CFSM network starts with empty, unbounded
FIFO queues.

Full merge is available through `Mpst.Scoped.Global.projectFull`. It
preserves send menus, unions compatible receive menus, and groups the
continuations for each shared label. The solver computes the greatest
lower bound under half subtyping. Successful plain projections are
bisimilar to their full projections.

`Mpst.Scoped.Async.full_compiled_traces_iff` establishes the same exact
FIFO trace correspondence for full-merge endpoints. The
[output-pruning proof](examples/FullMerge/OutputPruning.lean) exhibits a
global send prefix that would be lost if a merge removed an output label.
The [hidden-cycle example](examples/FullMerge/README.md) checks a wider
coinductive projection whose endpoints admit an extra prefix.

The [independent loops example](examples/IndependentLoops/Proof.lean)
checks that two disjoint communication pairs under a shared binder can
interleave in any order consistent with each channel's FIFO queue.

`Mpst.Scoped.Global.project` returns scoped local types for labelled branching
and guarded recursion. Plain merge requires identical local continuations
across branches for a role outside the choice channel. A loop that offers
the observer no actions projects to `end`. Retained local back edges must
be guarded by an action of that endpoint.

On recursion-free types, `Mpst.Scoped.Global.project_erase` proves agreement
with the original projection. For that fragment,
`Mpst.Scoped.Global.projection_step_iff` equates atomic global steps and
local rendezvous, including their projected residual endpoint types.

`Mpst.Theory.Linear` ports the recursion-free synchronous fragment of
`mpst-in-agda`. Lean checks both directions of the one-step correspondence
between global reduction and the configuration of projected local types. The
proof covers singleton-message prefixes and commutation of disjoint
communications.

Grammar references are the [Scribble-Java tutorial](https://www.doc.ic.ac.uk/~rhu/scribble/tutorial/)
and [Featherweight Scribble](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf).

`Mpst.Theory.Cfsm` compiles those linear local types to finite endpoint
automata. `Mpst.Linear.Cfsm.trace_iff` proves finite trace correspondence
between global reductions and synchronized runs of the projected machines,
including agreement on the residual local types. The product uses atomic
rendezvous.

`Mpst.Theory.AsyncCfsm` defines finite endpoint machines and their product
with directed FIFO channels. A send updates only its sender and enqueues a
message. A receive updates only its receiver and requires a matching queue
head. Lean checks that a matching pair of control transitions runs with one
message in flight and leaves the channels empty.

`Mpst.Cfsm.compileLocal` takes a closed scoped local type. It allocates a
state for each visible choice or termination and records a pending binder
on entry to `mu`. The next visible state anchors pending binders, and a
recursion variable becomes a back edge to its anchor. The compiler emits
one edge per alternative and checks guardedness, distinct labels, and
channel endpoints. [Recursive Quote](examples/RecursiveQuote/README.md)
shows the whole pipeline from source to both endpoint machines.
`Mpst.Cfsm.compileLocal_bisimulation` proves that every successfully
compiled machine matches its input local type step for step from the initial
state. The correspondence includes recursive back edges.

`Mpst.Theory.Compatibility` formalizes basic machines and multiparty
compatibility as the dual-path property from stable 1-bounded reachable
states. Internal alternations have verified FIFO executions from empty queues.
The definitions follow [Deniélou and Yoshida, ICALP 2013](https://arxiv.org/abs/1304.1902).
The paper’s synthesis and characterization theorems remain outside this development.

Run the regression tests with `lake exe mpst-tests`.

## Endpoint processes

`Mpst.Process.Proc` defines endpoint programs in Lean. A send chooses a label
and carries values whose types are determined by the payload signature. A receive
offers a labelled menu of Lean functions over those values. Conditionals choose
between programs at the same local type. Recursion uses `Fin` indices, and
`Mpst.Process.Endpoint` pairs a closed program with a local typing derivation.
The process syntax and typing follow [Zooid](https://arxiv.org/abs/2103.10269).
The fixed-session calculus with value-carrying FIFO buffers follows the setup
of [Precise Subtyping for Asynchronous Multiparty Sessions](https://arxiv.org/abs/2010.13925).

`Configuration.step_preservation` proves that a process step advances the
corresponding local configuration after erasing values down to their sorts.
`global_traces_of_run` and `compiled_traces_of_run` prove inclusion of the
resulting finite traces in the successfully projected global type and the
compiled CFSM network. The [recursive round trip](examples/ProcessRoundTrip/RoundTrip.lean)
checks both responses of a value-dependent server, two consecutive rounds,
and FIFO ordering for messages with the same label and sorts.

```sh
lake env lean examples/ProcessRoundTrip/RoundTrip.lean
```
