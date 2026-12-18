# Asynchronous Scribble correspondence

**Goal.** Prove that every successfully lowered, directed Scribble protocol has
exactly the finite send and receive traces of its generated global type.
Construct a step correspondence that relates residual states after every event,
including traces that end with outstanding messages.

Tasks 346–353 in [TODO.md](TODO.md) track the work.
This is a proposed proof strategy. The current checked result is synchronous.

## Public contract

Target the following statement in namespace `Mpst.Scribble`. The proposed
`Protocol.AsyncTraces` resolves names and sequencing with `resolveProtocol`,
embeds `resolved.source` in a fresh source runtime, and quantifies over the
final state of a [finite run](Mpst/Trace.lean) of the source LTS.

```lean
theorem lowerProtocol_surface_async_trace_iff
    {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered)
    (events : List (Scoped.Async.Event String String String)) :
    protocol.AsyncTraces events ↔ Scoped.Async.Traces lowered.type events
```

Keep the source semantics independent of lowering, normalisation, projection
and target transitions. Reuse the event vocabulary. Match direction, sender,
receiver, label and payload sorts exactly. Resolve once at the start.
Use [lowerProtocol_translates](Mpst/Scribble/Lower.lean) to obtain the
translation witness from successful lowering. It now has two cases.
The direct path provides `Surface.Translates`. For the graph path, extend the
residual relation to include `Surface.Corresponds` at initial states. Use
`Corresponds.view` to expose a finite `Frontier` and appeal to the relation
again behind transfers. Account for target unfolding independently of source
unfolding. The synchronous bisimulation alone cannot justify this step.

The reference target is [Scoped.Async.Step](Mpst/Scoped/Async.lean).
The scope is the existing directed unicast fragment. Normalisation completeness,
nested protocol declarations, payload subsorting, infinite traces and fairness
are separate questions. The [numbering proof](Mpst/Scribble/Indexed.lean)
already relates synchronous source steps across role alphabets. For the
asynchronous extension, generalise the source rules over the role type and
extend this relation to pending messages. [CompiledProtocol.traces_iff](Mpst/Scribble/PipelineProofs.lean)
already covers the indexed global and the generated FIFO network in both modes.

## 346 · Define the runtime and rules

Use `Mpst/Scribble/SurfaceAsync.lean`. Use a scoped runtime with
a fresh guard type for an unsent transfer, a sent transfer awaiting receipt,
and a binary choice. Mirror the structural edges of
[Surface.Source](Mpst/Scribble/Surface.lean) to reuse `Scoped.Term` substitution.
The source keeps its nested choices until a send selects a branch. Unfold
recursion as a premise of a visible step, with no silent event in the trace.

| Source form | Proposed observable transition |
| --- | --- |
| Ready transfer from A to B | Send the declared message and mark it pending. |
| Pending transfer from A to B | Receive exactly that message and expose the current continuation. |
| Under a ready transfer | Advance its continuation if the event subject is outside both A and B. |
| Under a pending transfer | Advance its continuation if the subject differs from B. A may send again. |
| Choice at A | A send by A commits to the selected branch's residual, including its pending message. |
| Under an unresolved choice | An event whose subject differs from A must advance both branches with the same event. Retain both residuals. |
| Recursion | Step from the capture-avoiding unfolding. End and free jumps have no rule. |

Use `Event.subject` throughout. A send acts for its sender and a receive for
its receiver. In the unresolved-choice case, derive the receiver restriction
from the exposed transfers on both sides. Check this explicitly for reachable
residuals. A receive by A cannot select a branch.

## 347 · Check the rules before attempting the simulation

Use `examples/ScribbleChoices/Async.lean` for short positive derivations and
negative inversion proofs. Work directly with source steps first.

- For A to B sending `x` then `y`, allow both sends before either receive.
  Reject receiving `y` before `x`, receiving twice, or B sending before it
  consumes `x`. Check a trace ending after just the first send.
- Adapt [the common and one-sided ping cases](examples/ScribbleChoices/SurfaceChoices.lean).
  A C-to-D send available in both branches may occur before A selects.
  Its receive may occur before or after selection. A one-sided ping cannot
  choose for A. Include a send from C **to B** under a ready A-to-B prefix
  to distinguish subject independence from synchronous disjointness.
- Select the last label of a nested three-way choice. Advance its continuation
  before the receive and check that a discarded branch cannot act.
- Exercise a recursive branch, a jump back to an outer binder, and two
  disjoint communication pairs under a shared loop. Derive a finite prefix
  in which one pair progresses twice while the other waits.

## 348 · Establish substitution and initialisation laws

Prove that source initialisation commutes with renaming, lifted substitution
and unfolding. Reuse [Scoped.Substitution](Mpst/Scoped/Substitution.lean).
The target lemmas `initial_rename`, `initial_substitute` and `initial_unfold`
in [AsyncQueueProjection.lean](Mpst/Scoped/AsyncQueueProjection.lean) currently
specialise roles to `Fin n`. Generalise the role-independent part if needed,
keeping existing callers compiling. Isolate the queue-specific results.

## 349 · Relate source and global residuals

Use `Mpst/Scribble/SurfaceAsyncTranslation.lean`. Define a
relation indexed by binder depth. Lift the stop, jump, transfer, loop,
leading expansion and directed join cases of `Surface.Translates`. Include
a pending case relating a single source message and its current continuation
to a target pending menu whose selected entry carries that message and a
related continuation. The other entries are inert. Preserve the selected
position even when the continuation advances.

Prove closure under related substitutions and unfolding. Prove the initial
bridge for every `Surface.Translates s g` by induction on that witness. Prove the graph case above as well, using `ChoiceRec.Test2` and `Test3` as regression cases.
The join case needs initialisation to distribute over menu concatenation.
For expansion use the unfolding laws from 348. This bridge lets the existing
executable proof supply all initial hypotheses.

## 350 · Prove menu operations for ready and pending states

Handle the first alternative and tail uniformly by viewing the complete
menu as a cons. Reconcile the full zero-based index with `sendTail` and
`receiveTail`, which use a tail index plus one. Establish both directions
of the following operations on the runtime alternative spine.

- Inject and split `At` witnesses across append. Right-hand indices shift by
  the number of alternatives on the left. Use positional evidence even when
  two actions have the same signature.
- Append and split `StepAll`, retaining the induction hypotheses for each
  continuation. Follow the pattern of `Across.split` in the synchronous proof.
- Connect `At` and `StepAt` at a fixed index. Recover the old selected
  continuation, its step and the new selected continuation. Conversely lift a
  step of that continuation, preserving all unselected entries.

## 351–352 · Prove both simulations

Use `Mpst/Scribble/SurfaceAsyncCorrespondence.lean`. For related
states S and G and any event e, establish both obligations.

```text
S —e→ S′  implies  ∃ G′, G —e→ G′ ∧ Related S′ G′
G —e→ G′  implies  ∃ S′, S —e→ S′ ∧ Related S′ G′
```

**351.** Induct on the source step. In the join case invert the translated
branch step. A selecting send yields the pending witness with its index
shifted as needed. An independent event recombines both advanced menus.
For a pending step use the selected continuation alone.

**352.** Induct mutually on target `Step`, `StepAll` and `StepAt`.
Strengthen the motives to quantify over every related source. Split a ready
menu to reconstruct the binary source choice. Reflect a pending receive
through its stored position. Reuse the structure of `Translates.backward`
and its auxiliary inversion lemmas. A counterexample to either direction
should become a small checked example before changing the rule or theorem.

## 353 · Connect the executable theorem and verify

Lift both simulations through `Run`, keeping related residuals. Derive the
public theorem above with `lowerProtocol_translates`. Export the new modules
from [Mpst.lean](Mpst.lean) and link the results from the README and bibliography.
Compare the actual rules with Figure 3 and §§4.1–4.2 of
[Featherweight Scribble](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf).
Document any differences in choice commitment, commuting events or unfolding.
Keep the question of whether every input has a normal form separate from
the proof for successful translations.

Follow [AGENTS.md](AGENTS.md) for each commit. Move finished items to Done
without renumbering. Run the following from the repository root, including
the new example once it exists.

```sh
lake build
lake exe mpst-tests
lake env lean examples/ScribbleChoices/Async.lean
rg --files -0 examples -g '*.lean' | xargs -0 -n 1 -P 4 lake env lean
git diff --cached --check
```

Inspect `#print axioms` for both step theorems and the public trace theorem.
The current synchronous proof uses only standard Lean axioms. Check that the
new proofs introduce no admitted obligations or project-specific axioms.
