# Multiparty session types in Lean

The project runs entirely in Lean 4. Scribble source parses to a surface AST.
A separate desugaring pass produces the literature-style global type
`p → q : { ℓᵢ(Sᵢ).Gᵢ }`, with recursion, de Bruijn variables, and termination.
Executable lowering returns a closed `Mpst.Scoped.Global … 0`. A binder
extends the context from `depth` to `depth + 1`, and variables have type
`Fin depth`. The scope-preserving encoding relates to the existing reduction
model through `ScopedControl.erase_encode`.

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

`Mpst.Scoped.Global.project` projects acyclic global types with distinct labels
and returns scoped local types.
It uses plain merge for a role outside the choice channel and checks that
this role sees identical local continuations in every branch.
`Mpst.Scoped.Global.project_erase` verifies that reifying the existing
projection preserves both its result and its success or failure.
`Mpst.Scoped.Global.projection_step_iff` proves that atomic global reduction and
local rendezvous agree on actions and residual endpoint types for this
projectable fragment.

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

The global reduction unfolds recursion by capture-avoiding substitution.
`Mpst.Cfsm.compileLocal` takes a closed `Mpst.Scoped.Local … 0` and checks
guardedness before producing a finite machine with back edges. The current executable
global projector accepts acyclic types.

`Mpst.Theory.Compatibility` formalizes basic machines and multiparty
compatibility as the dual-path property from stable 1-bounded reachable
states. Internal alternations have verified FIFO executions from empty queues.
The definitions follow [Deniélou and Yoshida, ICALP 2013](https://arxiv.org/abs/1304.1902).
The paper’s synthesis and characterization theorems remain outside this development.

Run the regression tests with `lake exe mpst-tests`.
