# Asynchronous Scribble correspondence

**Goal.** For every successful `Protocol.compile`, prove equality of finite
send and receive traces between the named Scribble source and the generated
CFSM network. Include prefixes with pending messages. Preserve the relation
between residuals after each event on the source-to-global part of the proof.

The last link is already checked. The first two links are proposed work.

| Comparison | Evidence | Tasks |
| --- | --- | --- |
| Named source ↔ indexed source | Extend [RoleTable.Numbers](Mpst/Scribble/Indexed.lean) to pending messages and separate events | 367–368 |
| Indexed source ↔ indexed global | Prove asynchronous correspondence for both cases of [Translation](Mpst/Scribble/Lower.lean) | 346–353, 365–366 |
| Indexed global ↔ FIFO network | Reuse [CompiledProtocol.traces_iff](Mpst/Scribble/PipelineProofs.lean) | 369 |

Follow [TODO.md](TODO.md) in dependency order. Start with 346–349. Then
365 and 366 can proceed independently, and 350 can proceed once the runtime
is fixed. Finish 351–353 using both initial bridges and the menu lemmas.
Task 367 can start after 348. Combine 353 and 367 in 368, then finish 369–370.

## Public contracts

Work in `Mpst.Scribble`. Define `Protocol.AsyncTraces` by resolving the
protocol with `resolveProtocol`, embedding `resolved.source` in the source
runtime and existentially quantifying the final state of a [finite run](Mpst/Trace.lean).
For a document with `do` calls, take the protocol returned by
[`Document.expandCalls`](Mpst/Scribble/Lower.lean) as the input to this
statement. Correspondence with a separate call-and-return semantics lies
outside this theorem. Keep the source definition independent of normalisation,
projection and target steps. Match direction, sender, receiver, label and payload sorts exactly.

The following are proposed signatures. Only the final composition is shown
with a proof body. Keep the original named lowering theorem as a separate
corollary for callers that never project.

```lean
theorem lowerProtocol_surface_async_trace_iff
    {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered)
    (events : List (Scoped.Async.Event String String String)) :
    protocol.AsyncTraces events ↔ Scoped.Async.Traces lowered.type events

def RoleTable.event (t : RoleTable) (e : Scoped.Async.Event t.Role String String) :
    Scoped.Async.Event String String String :=
  ⟨e.direction, t.action e.communication⟩

theorem IndexedProtocol.From.async_traces_iff {g : IndexedProtocol} {p : Protocol}
    (h : g.From p) (events : List (Scoped.Async.Event g.table.Role String String)) :
    p.AsyncTraces (events.map g.table.event) ↔ Scoped.Async.Traces g.type events

theorem CompiledProtocol.source_traces_iff (c : CompiledProtocol) {p : Protocol}
    (h : c.toIndexedProtocol.From p)
    (events : List (Scoped.Async.Event c.table.Role String String)) :
    p.AsyncTraces (events.map c.table.event) ↔
      ∃ after, Run Cfsm.Step (events.map Scoped.Async.Event.toCfsm)
        (Cfsm.initial c.network) after :=
  (h.async_traces_iff events).trans (c.traces_iff events)
```

Use indexed event lists as the common alphabet for the compiled theorem.
The left side recovers names in declaration order. Task 368 must also show
that every actual named source run has such an indexed witness, so the
statement cannot silently omit a source event.

The reference target is [Scoped.Async.Step](Mpst/Scoped/Async.lean).
Keep directed unicast choices and reactive commitment by the chooser's send.
There is no separate decision event. Exclude mixed choices, multicast,
refinement types, nested protocols, normalisation completeness, infinite
traces and fairness.

## 346 · Define the runtime and rules

Use `Mpst/Scribble/SurfaceAsync.lean`. Parameterise the scoped runtime by an arbitrary role type `ρ`, with
a fresh guard type for an unsent transfer, a sent transfer awaiting receipt,
and a binary choice. Mirror the structural edges of
[Surface.SourceOf ρ](Mpst/Scribble/Surface.lean) to reuse `Scoped.Term` substitution.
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

Use `Scoped.Async.Event.subject` throughout. A send acts for its sender and a receive for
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

Prove that initialisation commutes with renaming, lifted substitution and
unfolding on both sides for any role type. Reuse
[Scoped.Substitution](Mpst/Scoped/Substitution.lean). Generalise the
`initial_rename`, `initial_substitute` and `initial_unfold` group in
[AsyncQueueProjection.lean](Mpst/Scoped/AsyncQueueProjection.lean), currently
specialised to `Fin n`. Keep the queue-specific results indexed. Distinguish
renaming binder indices here from renaming participants in 367.

## 349 · Define the residual invariant

Use `Mpst/Scribble/SurfaceAsyncTranslation.lean`. Prove simulations on
**closed** runtimes. This matches the domain of `Surface.Corresponds`.
Keep open-term substitution lemmas for the direct path separate. A proposed
construction is an inductive closure with the following cases.

- Admit initial pairs with a direct or graph certificate. Tasks 365 and
  366 must show how to inspect each such pair for a step in either direction.
- Relate a ready source transfer to its singleton ready menu with related
  continuations. Relate a choice at A to the concatenation of two **ready**
  menus on the same A-to-B channel, each related to its own source branch.
- Relate a pending source transfer to a pending target menu at a specific
  position. Require matching channel, label, payload sorts and related
  **current** continuations at that position. Other alternatives are inert.
  A receive drops the menu. An independent step preserves the position.
- Allow the finite leading unfoldings needed to inspect a pair. Record their
  derivations explicitly so neither simulation can assume its own conclusion.

Specify inversion lemmas before writing the simulations. In particular a
selecting send from a ready menu must yield a pending source transfer and a
selected position. An event by another subject must preserve the ready
channel and menu shape and advance **all** continuations. These properties
must survive independent steps inside nested choices. An invariant restricted
to initial pairs would lose these residuals.

## 365 · Direct initial bridge

Induct on [Surface.Translates](Mpst/Scribble/Surface.lean) where structural
induction suffices. Reuse its substitution and unfolding lemmas before
embedding syntax in the runtime. Prove initialisation distributes over menu
append. For paired recursive binders inspect the step's unfolding premise
and relate the unfolded bodies. For leading source expansion use 348.
Keep paired recursion distinct from graph exposure. A bare structural
translation witness need not establish productivity of every binder.

## 366 · Graph initial bridge

Use [Corresponds.view](Mpst/Scribble/Graph.lean) on a closed graph pair.
It gives a finite target exposure and a `Frontier Corresponds` derivation.
Transport exposure through initialisation and prove that finite target
unfolding preserves and reflects a visible step with the same residual.
The two sides can unfold different numbers of binders.

Induct on the finite frontier. Handle stop, source expansion and directed
join structurally. At a transfer, put the continuation certificate back
into the initial-pair case of 349. Never recurse on an arbitrary back edge
while exposing a head. When an independent event passes a transfer, use
the smaller step derivation for its continuation. The resulting residual
may already contain pending messages, so close it with 349.

Use [ChoiceRec.scr](examples/ScribbleChoices/ChoiceRec.scr) for both checks.
In `Test2`, send `m` twice before receiving the first one, then select
`fin` and drain in order. In `Test3`, reach the decision after `m2, end`
and check the three alternatives, including the tail back edge. Check an
independent event across a recursive choice as well. The synchronous
bisimulation cannot justify the asynchronous bridge on its own.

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

Use the inversion lemmas from 349 and the two initial bridges. If following
an exposure would leave the step derivation unchanged, use a separate
induction on the finite exposure or frontier.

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

## 353 · Recover the named lowering theorem

Lift both simulations through `Run` for arbitrary roles. Prove a generic
`Translation.async_traces_iff` for closed source and global syntax. Use
`lowerProtocol_translates` to derive `lowerProtocol_surface_async_trace_iff`.
Exercise both lowering paths. No projection hypothesis belongs here.

## 367 · Number asynchronous source states and events

Extend the relation in [Indexed.lean](Mpst/Scribble/Indexed.lean) with
ready and pending transfers. Preserve chooser identity, binder structure,
message data and the advanced continuation. Prove initialisation respects
`RoleTable.Numbers` and the runtime relation respects unfolding.

Define `RoleTable.event` as above. Prove subject preservation and event
injectivity from `RoleTable.injective` and `action_injective`. Match each
indexed step by its named event. For each named step produce an indexed
event, its decoding equation and a related residual. In the both-branches
case, injectivity identifies the two indexed events. Test non-alphabetical
declaration order, an idle role and a receive after a recursive back edge.

## 368 · Connect the indexed global

Lift 367 to runs in both directions, including the existential indexed
witness for arbitrary named runs. Destructure `IndexedProtocol.From` to
obtain the successful resolution, numbering and translation witnesses.
Compose the numbering result with 353 to prove `IndexedProtocol.From.async_traces_iff`.
Use the indexed global stored in the certificate. There is no need to
compare the outputs of two separate projection runs.

## 369 · Connect the generated network

Prove `CompiledProtocol.source_traces_iff` by the composition above.
Use the result of [Protocol.compile](Mpst/Scribble/Pipeline.lean) directly.
For a successful checked result `out`, apply
`out.val.source_traces_iff out.property.1 events`. The document helper
`compileSource` discards the source witness. Use the per-protocol entry
point when proving a claim about a particular parsed declaration.

Run the [checked Test2 pattern](examples/ScribbleChoices/OutputCompatibility.lean)
with both projection modes. Cover the empty trace, a prefix with outstanding
sends and a completed exchange. The network starts with empty unbounded
directed FIFO queues. Reuse the stored projection and compilation proofs.

## 370 · Verify and document the result

Export the new modules from [Mpst.lean](Mpst.lean) and link the results from the README and bibliography.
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

Inspect `#print axioms` for both simulations, asynchronous numbering and all three public trace theorems.
The current synchronous proof uses only standard Lean axioms. Check that the
new proofs introduce no admitted obligations or project-specific axioms.
