# Crash-stop MPST

See the [LMCS theorem map](LMCS.md) for the journal results, the
[crash invariants](Async/Core/Annotations.lean), proof dependencies and the
[NBAC case study](LMCS.md#section-6-and-reproducibility).

## Synchronous fragment

The synchronous model covers [CONCUR 2022](../../BIBLIOGRAPHY.md#extension-theories),
Definitions 5–8 and single-session subject reduction. The
[asynchronous fragment](#asynchronous-fragment) covers buffered sessions,
including the [committed repair](#general-correspondence-for-the-committed-repair).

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
- [Lexer](../Scribble/Syntax/Lexer.lean) proves `tokenizeDialect_sound` for
  the existing lexical grammar. Dialect selection is regression-tested.
  The grammar itself treats directives as comments.

### Model and limits

A single session has participants in `Fin n`, a reliability predicate and a
reserved recovery label. A missing endpoint denotes permanent failure. A
live endpoint exposing end has completed normally. The process and type
semantics share the same reduction rules. An unreliable unfinished endpoint
can crash. A send to a failed peer advances only the sender, while an input
from that peer can take only an empty-payload recovery branch.

The safety invariant requires matching receives, recovery from stopped
senders and closure under all permitted reductions. Admissible contexts
exclude reserved outputs and recovery branches with payloads. These
conditions imply neither progress nor fairness. The synchronous model
excludes delegation, multiple sessions, arbitrary session restrictions and
general subsumption. Exact input typing permits singleton recovery menus.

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
definitions and theorems below. The table concerns the two-role stream fragment.

| Paper | Lean result |
| --- | --- |
| Definitions 8–9, Figure 8 | [Semantics](Async/Core/Semantics.lean) uses arbitrary finite roles, a reliability predicate, scoped recursive endpoints and per-pair FIFOs. `Step.available` preserves queue availability. `Step.outgoing`, `Step.loss` and `Step.no_early_detection` isolate the failure cases. |
| Definitions 13–17 | [Safety](Async/Safety/Definition.lean) includes explicit unfolding closure. A fair suffix has no further crashes. Finite paths repeat their last state with no events. `safe_property` shows the union of safety invariants is itself one. |
| Definitions 3, 5–6, 10 | [Global](Async/Core/Global.lean) defines a finite stream fragment. `Stream.Move` operates on global syntax independently of the configuration rules. A failure marks the first unsent interaction and preserves the in-flight prefix. |
| Theorems 11–12 | [Association](Async/Association/Association.lean) proves `complete` from configuration to global and `sound` from global to configuration. Exact projection permits matching each action in both directions. `runs_iff` relates finite runs including their final states. |
| Lemma 18, Theorem 19 | [Properties](Async/Safety/Properties.lean) proves safety, deadlock freedom and liveness for all stream projections, including runtime states. `Stream.by_projection` packages the three initial guarantees. |

### Scope of stream projection

A stream has one unreliable sender and one reliable receiver. Other participants
are ended. Each interaction offers one data message and a terminating crash
branch. Arbitrarily many messages can be in flight. Local labels use `some l`
for ordinary data and `none` for recovery. The sender never projects a recovery output.
The LTS uses exposed termination for the crash guard and exact payload sorts.

### Journal merge laws

[Section 4.1 of the LMCS version](https://lmcs.episciences.org/15526/pdf#page=11)
combines full input union with a restriction on input subtyping. A subtype
may accept extra ordinary messages but cannot add a crash handler.
[JournalMerge](Async/Journal/Merge.lean) models Definitions 4.3–4.4 on live
scoped local types. It compares unfolded heads coinductively, so recursive
merge is semantic rather than binder-by-binder. It checks distinct labels,
ordinary outputs and a non-crash alternative at observed input heads.
Here `stop` is outside the live syntax. [JournalBridge](Async/Journal/Bridge.lean)
proves reflexivity on well-formed endpoints and embeds journal subtyping
into `Async.Below`. We use structural refinement throughout correspondence.
[Detection](Async/Liveness/Detection.lean) proves that it preserves exactly the enabled
detections along matching runs from a safe reference.

* **4.6.** Write `P = p&{a.end}` and `H = p&{a.end, crash.end}`.
  The merge of H and P is H, yet H ≰ P by [Sub-&]. For a given merge and
  operand, `lower_iff` characterises exactly when the bound holds.
  At every pair of menus reached along a shared label path, both must
  agree on whether crash is offered (`Agree`).
* **4.7.** `greatest` proves that any common lower bound is below the
  merge, with no extra agreement premise. In the example above there is
  no common lower bound, so this does not imply 4.6.
* **4.8.** Take the two rows below. Each left operand is below the
  corresponding right operand. The extra ordinary input a in the first
  row contributes H to the left merge. Comparing the results at a would
  require H ≤ P. The proof of `monotone_indexed` uses agreement between
  the left merge and each left operand only.

| | Left | Right |
|---|---|---|
| 1 | `p&{b.end, a.H}` | `p&{b.end}` |
| 2 | `p&{a.P}` | `p&{a.P}` |
| Merge | `p&{b.end, a.H}` | `p&{b.end, a.P}` |

Run `lake env lean examples/CrashStop/JournalMerge.lean` after building to
check [both witnesses](../../examples/CrashStop/JournalMerge.lean).
The same file proves [a reachable failure of the journal bound](LMCS.md#why-structural-subtyping-is-used)
under a fixed reliability policy. An uninvolved role retains a handler for
a reliable sender when a crash elsewhere selects the plain continuation.

### Multiparty protocols and processes

The [general examples](../../examples/CrashStop/General.lean) check a three-role
choice in which the uninvolved party must merge three different inputs, a scoped
recursive protocol, a missing handler, output subtyping, a concrete payload and
recovery. Run `lake env lean examples/CrashStop/General.lean` after building.

- [Projection](Async/Projection/Projection.lean) validates guardedness, distinct labels,
  nonempty data choices and recovery coverage. `Protocol.project` takes a
  reliability predicate, a role and a closed scoped global. Check every role
  for projectability. Plain projection preserves source binders when possible.
  The regular full-merge projector handles differing compatible menus.
- [Runtime](Async/Core/Runtime.lean) defines role removal and global steps. Keep the
  failure set alongside the runtime term. `Protocol.transition` updates both.
- [Subtyping](Async/Core/Subtyping.lean) defines structural endpoint refinement and
  the all-branch queue association. `Refines.safe` and `Refines.runs` preserve
  safety and simulate finite executions **assuming the reference configuration
  is safe**. This is a conditional transfer result. A successful projection
  alone does not supply this premise.
- [Processes](Async/Process/Syntax.lean) use one value-carrying program per role and
  pairwise FIFOs. `Network.subject_reduction` preserves typing for every
  finite run. [Input fidelity](Async/Liveness/Responsiveness.lean) gives concrete
  receive and detection steps after typed runs from safe configurations.
  [Fidelity](Async/Safety/Fidelity.lean) allows an implementation to choose another
  data output on the same channel. Receives, crashes and detections match
  exactly. `Network.deadlock_free` transfers deadlock freedom assuming the
  reference types are deadlock-free and reachable internal choices never
  offer the reserved recovery tag.
  This model uses exact payload signatures and the existing recursive process
  calculus. It does not include delegation or arbitrary session restrictions.

The [checked obstruction](PENDING.md) explains why the general configuration-to-global
direction fails for the printed all-branch context rule. [Selected.lean](Async/Core/Selected.lean) checks a candidate change to both
the global rule and queue association on that witness. The stream theorems
above concern their own global semantics. The committed repair has a general correspondence proof.
The committed semantics also supports the projection guarantees below.
The crash-aware Scribble frontend remains open.

### What subtyping transfers

[Reducibility](Async/Safety/Reducibility.lean) proves that any enabled reference action
has a matching action in a refinement when the reference forbids recovery
outputs. An output may select another label on the same channel. Together with
safety of the reference, this gives `Refines.reducible_iff`.
`Associated.common` isolates two additional premises for a common global and
local successor in Theorem 12. One needs progress of the exact projection
and a forward match for the chosen local step. The latter fails in general
for the printed rule. This does not refute Theorem 12 on its own.

[Fair paths](Async/Safety/Transfer.lean) are lifted by constructing a reference run
with the same event at each index. Reverse reducibility transports the three
fairness obligations. The reference then supplies eventual delivery and input
response. `Refines.live_transfer` needs live reference types whose reachable
outputs carry data. `Refines.deadlockFree` additionally requires that refined
endpoints exposing end already be syntactic end. This matters because the
terminal-state test in Definition 15 is syntactic. `Associated.transfer`
packages these conditional results.

### General correspondence for the committed repair

Read [the pending-send analysis](PENDING.md) before using the alternative
rules. [Independent.lean](Async/Core/Independent.lean) shows why changing only the
pending transition and queue rules is insufficient with four participants.
[Committed projection](Async/Core/Committed.lean) and [reduction](Async/Core/CommittedStep.lean)
provide an opt-in alternative to the published rule. The [checked examples](Async/Examples/Committed.lean)
cover both witnesses, recursion, sender failure and receiver failure. [Correspondence.lean](Async/Correspondence/Forward.lean)
proves both directions for well-formed states with an associated configuration.
Every local step has a global match with the same action. Global reducibility
guarantees a common action, allowing implementations to narrow outputs.
Both directions preserve association. `Checked.run` lifts finite implementation
runs to global runs from checked sources, including recursion and full merge.

See [the proof and its limits](PENDING.md#correspondence-results-and-limits)
and the [three-role crash example](../../examples/CrashStop/General.lean).
The repair remains opt-in.

### Multiparty projection guarantees

[Checked.by_projection](Async/Safety/Guarantees.lean) proves communication safety,
deadlock freedom and fair liveness for the committed initial configuration.
The source must be guarded, have distinct labels, cover unreliable senders
with recovery branches and project successfully at every role. The
[examples](../../examples/CrashStop/General.lean) cover full receive merge
and a recursive sender that can keep sending before its peer reads.

* [Safety](Async/Safety/ProjectionSafety.lean) follows from queue alignment and
  projection. A waiting receiver accepts the head message. It can detect
  a failed sender once the queue is empty.
* [Progress](Async/Safety/ProjectionProgress.lean) forces every live endpoint in
  a stuck configuration to expose termination. [Canonical ends](Async/Projection/CanonicalEnds.lean)
  upgrades this to literal termination for both projectors.
* After any finite prefix with permitted crashes, consider a fair suffix
  without further crashes. [Fair progress](Async/Liveness/FairProgress.lean) bounds
  the prefixes blocking an event, allowing independent actions to interleave.
  Every [waiting input](Async/Liveness/FairResponse.lean) gets a response on its
  channel and every [FIFO head](Async/Liveness/FairDrain.lean) is consumed. There
  is no bound on the number of intervening independent actions.

`Checked.refinement` transfers safety and fair liveness to all refinements.
Deadlock freedom additionally needs `Always R CanonicalEnds` on the
implementation because a subtype can introduce `μt.end`.

### Governing a process network

[ProcessSession](Async/Process/Session.lean) defines `Committed.Session`
using runtime shape, validity, association and network typing. A checked
source and a network typed at its projections yield `Checked.session`.
The following results use the committed repair and the process calculus
described above.

| [LMCS §5.2](https://lmcs.episciences.org/15526/pdf#page=25) | Lean result |
|---|---|
| 5.2 | `Session.subject_reduction` matches each concrete step with a global step carrying the same action and preserves session typing. Internal evaluation is folded into the step. |
| 5.3 | `Session.fidelity` finds a common next action when the global type can move. The program may resolve an internal choice differently. |
| 5.5 | `Session.deadlock_free` proves that every surviving program terminates at a stuck state and its incoming queues are empty. Incoming queues are unavailable exactly for crashed receivers. This uses exposure of end and needs no canonical-end hypothesis. |
| 5.7 | `Session.live` gives the finite continuations below. |

### Session liveness with crashes

[Definition 5.6 and Theorem 5.7](https://lmcs.episciences.org/15526/pdf#page=26)
ask for a finite continuation from each reachable session, including
sessions reached through crashes. [ProcessLiveness](Async/Process/Liveness.lean)
proves this for the committed model. `Realized.session_liveness` handles
runtime configurations. `Checked.session_liveness` and
`Checked.refined_session_liveness` start from checked source projections
and their refinements. Each requires a network typed at that configuration.
See `live_net` in the [value-carrying example](../../examples/CrashStop/General.lean).

1. [ProcessSchedule](Async/Process/Schedule.lean) proves that a non-crashing
   step preserves unrelated enabled actions. Detection competes as an
   input on a drained channel. The FIFO scheduler supplies a fair suffix.
2. [ProcessFairness](Async/Process/Fairness.lean) lifts each such execution
   to a fair configuration path. An implementation can choose its own
   permitted output. Receives and detection match exactly after erasure.
3. `Network.session_liveness` extracts finite witnesses. A waiting program
   takes an actual branch with a payload or the recovery signal. A queued
   head is consumed with its original value, even if a later message
   has the same erased signature.

The model uses one FIFO per ordered pair. In clause (i) the remaining
queue is the original tail followed by any intervening appends. The proof
does not assert literal equality with the old tail as printed in §5.2.
Crashes may occur anywhere in the finite prefix. The witnessing suffix
needs no further crashes.
