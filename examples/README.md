# Examples

Run the commands below from the repository root with the pinned
[Lean toolchain](../lean-toolchain). The [theory guide](../Mpst/README.md)
links each result to its proof.

```sh
lake build
lake env lean --run examples/TwoBuyer/Walkthrough.lean
lake env lean --run examples/RecursiveQuote/Walkthrough.lean
lake exe mpst cfsm examples/Calls.scr
```

The two walkthroughs print stage transcripts. For a proof-only file, use
`lake env lean` without `--run`. To check all examples, including the
proofs that are outside the package build, run the following command.

```sh
rg --files -0 examples -g '*.lean' | xargs -0 -n 1 -P 4 lake env lean
```

## Classical protocols

| Example | What it shows |
| --- | --- |
| [Two Buyer](TwoBuyer/README.md) | Scribble, surface AST, global type, local projections, and three compiled endpoint machines. |
| [Scribble choices](ScribbleChoices/README.md) | Independent actions across choices and guarded jumps through nested loops. |
| [Recursive Quote](RecursiveQuote/README.md) | A request/reply loop, an exit branch, and the resulting CFSM back edges. |
| [Independent loops](IndependentLoops/Proof.lean) | Two disjoint communication pairs can interleave under a shared recursion binder, subject to per-channel FIFO order. |
| [Full merge](FullMerge/README.md) | Checked counterexamples for pruning outputs and for a wider coinductive projection that admits an extra finite prefix. |
| [Recursive process round trip](ProcessRoundTrip/RoundTrip.lean) | A server computes its response from a received value. Lean checks both responses, two successive rounds, and FIFO ordering for messages with the same label and sorts. |
| [Branch-dependent payloads](AsyncAssociation/PayloadBranching.lean) | A worker sends an integer before the controller selects a branch. Lean verifies global correspondence and process liveness. A separate execution checks coercion to a receiver’s rational value. |
| [Control and data](AsyncPreciseness/ControlAndData.lean) | Alternating control labels refute asynchronous subtyping, while every typed replacement preserves fair FIFO liveness. |
| [Nonregular output witness](AsyncPreciseness/NonregularOutput.md) | A Thue–Morse output policy refutes asynchronous subtyping even though every finite-state output policy has a match. |
| [Auxiliary calls](Calls.scr) | Call expansion with scoped helper recursion and a recursive role permutation. See the [expansion rules](../Mpst/Scribble/README.md#auxiliary-protocols-and-calls). |

## Association and subtyping

- [Extra context roles](AsyncAssociation/ExtraContextRole.md),
  [payload subsorting](AsyncAssociation/PayloadBranching.md) and
  [output inversion](AsyncAssociation/OutputInversion.md) explain the
  counterexamples and link the corresponding proofs.
- [Global transitions](AsyncAssociation/GlobalStep.lean),
  [projection](AsyncAssociation/Projection.lean) and
  [subsorting](AsyncAssociation/Subsorting.lean) exercise association.
  Compare [receive contexts](AsyncAssociation/ReceiveContext.lean),
  [receive preservation](AsyncAssociation/ReceivePreservation.lean)
  and [send contexts](AsyncAssociation/SendContext.lean).
- [Synchronous preciseness](SyncPreciseness/Proof.lean) distinguishes
  recursive endpoints that agree on the first send.
- For asynchronous replacement, compare [an unexpected output](AsyncPreciseness/Replacement.lean),
  [a missing branch](AsyncPreciseness/BranchAbsence.lean),
  [delayed failure](AsyncPreciseness/Refinement.lean) and
  [alternating output policies](AsyncPreciseness/OutputPolicy.lean).

## Refined protocols

These are Lean proofs. Check each with `lake env lean` and its file path.

| Example | What it shows |
| --- | --- |
| [Knowledge](Refinement/Knowledge.lean) and [Hidden](Refinement/Hidden.lean) | Context expansion and restrictions on reading hidden variables. |
| [Hello](Refinement/Hello.lean) | All six interleavings of two independent message sequences. |
| [Loop](Refinement/Loop.lean) and [Nested](Refinement/Nested.lean) | Recursion parameters, contextual participation and nested projection. |
| [Overtake](Refinement/Overtake.lean) | Two iterations overtake pending messages while preserving projectability and progress. |
| [Erasure](Refinement/Erasure.lean) | A counterexample to bottom-up projection and its repair. |
| [Convergence](Refinement/Convergence.lean) | Failure of transitivity and the distinction between convergence and offer inclusion. |

## Extension dialects

| Guide | Checked examples |
| --- | --- |
| [Crash-stop](../Mpst/CrashStop/README.md) | [Synchronous Ping](CrashStop/Ping.lean), [buffer drainage before detection](CrashStop/Buffered.lean), [multiparty projection](CrashStop/General.lean), [journal merge counterexamples](CrashStop/JournalMerge.lean) and [non-blocking atomic commitment](CrashStop/NBAC.lean) |
| [Explicit connections](../Mpst/Connection/README.md) | [Reconnect](Connection/Reconnect.lean), [optional participation](Connection/Travel.lean), [validation failures](Connection/Validation.lean), [outer jumps](Connection/Outer.lean) and [unbounded streaming](Connection/Stream.lean) |
| [Connection correspondence](../Mpst/Connection/README.md#correspondence-from-projection) | [Handshake choice](Connection/Relay.lean), [nested data choices](Connection/DataChoice.lean), [repeated relayed decisions](Connection/Repeat.lean) and [a supplier who skips the quote loop](Connection/Optional.lean) |
