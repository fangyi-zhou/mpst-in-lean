# Crash-stop MPST

## Synchronous fragment

The first implementation targets [CONCUR 2022](../../BIBLIOGRAPHY.md#extension-theories),
Definitions 5–8 and the single-session subject reduction argument. Track progress
in [TODO.md](../../TODO.md), items 380–385.

### Opting in

Lean clients import `Mpst.CrashStop.Sync`. Keep the extension in its own
namespace and mark examples with `/- (*# CrashStop #*) -/`. In Scribble the
corresponding νScr-style directive is `(*# CrashStop #*)`. A document has one dialect. Omit the pragma or use `(*# Classical #*)` for
classical MPST. `Mpst.Scribble.tokenizeDialect` returns the dialect and positioned
tokens. Unknown, repeated, combined and late declarations are errors. The
classical parser rejects CrashStop before lowering. Crash-aware projection is currently a Lean API only.

### Checked results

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

### Model and proof obligations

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

### Boundaries

No delegation, multiple sessions, general subsumption or process restrictions.
The existing exact input typing admits singleton recovery menus. The special
subtyping rule for those menus needs separate work before adding subsumption.
For liveness, distinguish reductions without new crashes from reductions under
reliability assumptions and specify fairness and pure recovery explicitly.

## Asynchronous fragment

Import `Mpst.CrashStop.Async` for the asynchronous semantics of the same
dialect. Run `lake env lean examples/CrashStop/Buffered.lean` after `lake build`.
The [example](../../examples/CrashStop/Buffered.lean) checks this run.

```text
send A → send B → sender crashes → receive A → receive B → detect
```

Detection is impossible both before A and between A and B. A third interaction
is essential here. It leaves the sender active after B and gives the receiver
a place to detect the failure. The example also checks immediate failure and
output to a failed receiver.

### Checked results

The [ECOOP 2023 paper](../../BIBLIOGRAPHY.md#extension-theories) numbers the
definitions and theorems below. See [tasks 387–393](../../TODO.md).

| Paper | Lean result |
| --- | --- |
| Definitions 8–9, Figure 8 | [Semantics](Async/Semantics.lean) uses arbitrary finite roles, a reliability predicate, scoped recursive endpoints and per-pair FIFOs. `Step.available` preserves queue availability. `Step.outgoing`, `Step.loss` and `Step.no_early_detection` isolate the failure cases. |
| Definitions 13–17 | [Safety](Async/Safety.lean) includes explicit unfolding closure. A fair suffix has no further crashes. Finite paths repeat their last state with no events. `safe_property` shows the union of safety invariants is itself one. |
| Definitions 3, 5–6, 10 | [Global](Async/Global.lean) defines a finite stream fragment. `Stream.Move` operates on global syntax independently of the configuration rules. A failure marks the first unsent interaction and preserves the in-flight prefix. |
| Theorems 11–12 | [Association](Async/Association.lean) proves `complete` from configuration to global and `sound` from global to configuration. Exact projection permits matching each action in both directions. `runs_iff` relates finite runs including their final states. |
| Lemma 18, Theorem 19 | [Properties](Async/Properties.lean) proves safety, deadlock freedom and liveness for all stream projections, including runtime states. `Stream.by_projection` packages the three initial guarantees. |

### Scope of the projection proofs

A stream has one unreliable sender and one reliable receiver. Other participants
are ended. Each interaction offers one data message and a terminating crash
branch. Arbitrarily many messages can be in flight. Local labels use `some l`
for ordinary data and `none` for recovery. The sender never projects a recovery output.
The LTS uses exposed termination for the crash guard and exact payload sorts.

### Multiparty protocols and processes

The [general examples](../../examples/CrashStop/General.lean) check a three-role
choice in which the uninvolved party must merge three different inputs, a scoped
recursive protocol, a missing handler, output subtyping, a concrete payload and
recovery. Run `lake env lean examples/CrashStop/General.lean` after building.

- [Projection](Async/Projection.lean) validates guardedness, distinct labels,
  nonempty data choices and recovery coverage. `Protocol.project` takes a
  reliability predicate, a role and a closed scoped global. Check every role
  for projectability. Plain projection preserves source binders when possible.
  The regular full-merge projector handles differing compatible menus.
- [Runtime](Async/Runtime.lean) defines role removal and global steps. Keep the
  failure set alongside the runtime term. `Protocol.transition` updates both.
- [Subtyping](Async/Subtyping.lean) defines structural endpoint refinement and
  the all-branch queue association. `Refines.safe` and `Refines.runs` preserve
  safety and simulate finite executions **assuming the reference configuration
  is safe**. This is a conditional transfer result. A successful projection
  alone does not supply this premise.
- [Processes](Async/Process.lean) use one value-carrying program per role and
  pairwise FIFOs. `Network.subject_reduction` preserves typing for every
  finite run. [Input fidelity](Async/Responsiveness.lean) gives concrete
  receive and detection steps after typed runs from safe configurations.
  [Fidelity](Async/Fidelity.lean) allows an implementation to choose another
  data output on the same channel. Receives, crashes and detections match
  exactly. `Network.deadlock_free` transfers deadlock freedom assuming the
  reference types are deadlock-free and reachable internal choices never
  offer the reserved recovery tag.
  This model uses exact payload signatures and the existing recursive process
  calculus. It does not include delegation or arbitrary session restrictions.

The [checked obstruction](PENDING.md) explains why the general configuration-to-global
direction fails for the printed all-branch context rule. [Selected.lean](Async/Selected.lean) checks a candidate change to both
the global rule and queue association on that witness. The stream theorems
above concern their own global semantics. The committed repair has a general correspondence proof.
The committed semantics also supports the projection guarantees below.
The crash-aware Scribble frontend remains open.

### What subtyping transfers

[Reducibility](Async/Reducibility.lean) proves that any enabled reference action
has a matching action in a refinement when the reference forbids recovery
outputs. An output may select another label on the same channel. Together with
safety of the reference, this gives `Refines.reducible_iff`.
`Associated.common` isolates two additional premises for a common global and
local successor in Theorem 12. One needs progress of the exact projection
and a forward match for the chosen local step. The latter fails in general
for the printed rule. This does not refute Theorem 12 on its own.

[Fair paths](Async/Transfer.lean) are lifted by constructing a reference run
with the same event at each index. Reverse reducibility transports the three
fairness obligations. The reference then supplies eventual delivery and input
response. `Refines.live_transfer` needs live reference types whose reachable
outputs carry data. `Refines.deadlockFree` additionally requires that refined
endpoints exposing end already be syntactic end. This matters because the
terminal-state test in Definition 15 is syntactic. `Associated.transfer`
packages these conditional results.

### General correspondence for the committed repair

Read [the pending-send analysis](PENDING.md) before using the alternative
rules. [Independent.lean](Async/Independent.lean) shows why changing only the
pending transition and queue rules is insufficient with four participants.
[Committed projection](Async/Committed.lean) and [reduction](Async/CommittedStep.lean)
now provide an opt-in candidate semantics. The [checked examples](Async/CommittedExamples.lean)
cover both witnesses, recursion, sender failure and receiver failure. [Correspondence.lean](Async/Correspondence.lean)
proves both directions for well-formed states with an associated configuration.
Every local step has a global match with the same action. Global reducibility
guarantees a common action, allowing implementations to narrow outputs.
Both directions preserve association. `Checked.run` lifts finite implementation
runs to global runs from checked sources, including recursion and full merge.

See [the proof and its limits](PENDING.md#correspondence-results-and-limits)
and the [three-role crash example](../../examples/CrashStop/General.lean).
The repair remains opt-in.

### Multiparty projection guarantees

[Checked.by_projection](Async/Guarantees.lean) proves communication safety,
deadlock freedom and fair liveness for the committed initial configuration.
The source must be guarded, have distinct labels, cover unreliable senders
with recovery branches and project successfully at every role. The
[examples](../../examples/CrashStop/General.lean) cover full receive merge
and a recursive sender that can keep sending before its peer reads.

* [Safety](Async/ProjectionSafety.lean) follows from queue alignment and
  projection. A waiting receiver accepts the head message. It can detect
  a failed sender once the queue is empty.
* [Progress](Async/ProjectionProgress.lean) forces every live endpoint in
  a stuck configuration to expose termination. [Canonical ends](Async/CanonicalEnds.lean)
  upgrades this to literal termination for both projectors.
* After any finite prefix with permitted crashes, consider a fair suffix
  without further crashes. [Fair progress](Async/FairProgress.lean) bounds
  the prefixes blocking an event, allowing independent actions to interleave.
  Every [waiting input](Async/FairResponse.lean) gets a response on its
  channel and every [FIFO head](Async/FairDrain.lean) is consumed. There
  is no bound on the number of intervening independent actions.

`Checked.refinement` transfers safety and fair liveness to all refinements.
Deadlock freedom additionally needs `Always R CanonicalEnds` on the
implementation because a subtype can introduce `μt.end`.
