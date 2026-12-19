# Crash-stop MPST

## Synchronous fragment

The first implementation targets [CONCUR 2022](../../BIBLIOGRAPHY.md#extension-theories),
Definitions 5–8 and the single-session subject reduction argument. Track progress
in [TODO.md](../../TODO.md), items 380–385.

## Opting in

Lean clients import `Mpst.CrashStop.Sync`. Keep the extension in its own
namespace and mark examples with `/- (*# CrashStop #*) -/`. In Scribble the
corresponding νScr-style directive is `(*# CrashStop #*)`. A document has one dialect. Omit the pragma or use `(*# Classical #*)` for
classical MPST. `Mpst.Scribble.tokenizeDialect` returns the dialect and positioned
tokens. Unknown, repeated, combined and late declarations are errors. The
classical parser rejects CrashStop before lowering. There is no crash-aware global projection in this milestone.

## Checked results

Run `lake build` and `lake env lean examples/CrashStop/Ping.lean`.
The [example](../../examples/CrashStop/Ping.lean) proves an invariant for Ping,
exhibits the concrete crash and detection run, and refutes safety after
removing the recovery branch.

- [Semantics](Sync/Semantics.lean) defines the two instances
  of `Reduction`. The theorem `Reduction.permanent` rules out resurrection.
- [Safety](Sync/Safety.lean) proves `step_preservation`,
  `subject_reduction` for finite runs under any safety invariant and
  `Safe.after_run`. The latter gives an actual transmission or detection step
  when the corresponding concrete endpoint actions are available. It makes
  no scheduling guarantee.
- [Classical](Sync/Classical.lean) proves
  `step_classical_iff` and `typeStep_classical_iff` from all-live states.
- [Lexer](../../Mpst/Scribble/Lexer.lean) proves `tokenizeDialect_sound` for
  the existing lexical grammar. Dialect selection is regression-tested.
  The grammar itself treats directives as comments.

## Model and proof obligations

1. Fix a single session with participants `Fin n`, a predicate of reliable
   roles and a reserved recovery label. Reuse scoped recursive local types,
   value-dependent input continuations and exact payload sorts. A missing endpoint
   denotes permanent failure. A live endpoint exposing end has completed normally.
2. Instantiate one reduction relation at processes and types (Figure 3).
   A matching pair advances together. An unreliable, unfinished endpoint can
   crash. An output to a stopped peer advances only the sender. An input from
   a stopped peer can take only the empty-payload recovery branch. Use the
   same transmission event for delivered and discarded sends. Prove permanence.
3. Instantiate Definition 8 with an arbitrary invariant. Require matching
   receives for facing outputs, recovery for inputs facing a stopped peer,
   and closure under all permitted reductions. Exclude reserved outputs and
   payload-bearing recovery branches from admissible contexts. Prove preservation
   under event erasure and lift both compatibility obligations to processes
   after every finite run. Do not assume progress or fairness.
4. With all roles reliable and no reserved label, prove both directions of
   the step correspondence from all-live states, including the shape of every
   successor. Check both process and type instantiations.
5. Exercise normal delivery, loss, recovery, forbidden reliable crashes and a
   missing handler after a reachable failure. Check pragma handling through
   the public frontend, build the package and audit proof dependencies.

## Boundaries

No delegation, multiple sessions, general subsumption or process restrictions.
The existing exact input typing admits singleton recovery menus. The special
subtyping rule for those menus needs separate work before adding subsumption.
For liveness, distinguish reductions without new crashes from reductions under
reliability assumptions and specify fairness and pure recovery explicitly.

## Asynchronous fragment

Use the same CrashStop dialect. Select the semantics by importing
`Mpst.CrashStop.Async` in Lean. The [ECOOP 2023 paper](../../BIBLIOGRAPHY.md#extension-theories)
has separate global and configuration transition systems. Keep the proof
directions distinct, especially when moving beyond exact projection.

1. **Configurations (Definitions 8–9).** Use scoped recursive local types,
   a reserved recovery constructor and one FIFO per directed pair. A crash
   disables all and only queues into the failed role. Output to an unavailable
   queue is lost. An empty available queue and a stopped sender permit detection.
   Prove availability is invariant and pending data excludes detection.
2. **Properties (Definitions 13–17).** Include unfolding closure, matching
   heads, recovery and closure under permitted failures. Check terminal queues,
   and distinguish arbitrary reachable prefixes from fair suffixes without
   further failures. Fairness concerns enabled actions. Liveness concerns
   queued heads and waiting inputs.
3. **First global fragment (Definitions 3, 5–6, 10).** A fixed unreliable sender
   streams a finite sequence of messages to a reliable receiver. Each interaction
   offers normal delivery and a terminating crash branch. Represent in-flight
   prefixes explicitly, including a pending detection behind real data.
   Project away the recovery label at the sender. Use exact endpoints and
   queue contents as the association. Define global steps independently.
4. **Correspondence (Theorems 11–12).** Invert each configuration step from
   an associated state. Construct a configuration step for each global step
   in this exact fragment. Lift to finite executions and derive safety,
   deadlock freedom and liveness. Exercise early and late failure.
5. **Scope.** General multiparty choices, merge, recursive global types,
   subtype association, process typing and global Scribble syntax need further
   work. No inference from the stream fragment to the whole paper is intended.
