# Designing MPST extensions in Lean

**Implemented extensions** include [crash-stop MPST](Mpst/CrashStop/README.md)
and [explicit connections](Mpst/Connection/README.md). Other extensions remain deferred. The
classical calculus and the directed-choice Scribble frontend stay as they are.
The [bibliography](BIBLIOGRAPHY.md#extension-theories) indexes the source papers.
The comparisons below are research questions unless explicitly marked as existing results.

## Dependency rule

Keep one repository with multiple independently importable theories. Each theory
owns its syntax, operational rules, typing, admissibility conditions and proofs.
Share a construction when a second theory needs it. Extract a theorem only when
its proof uses exactly the shared assumptions. Keep the classical proofs independent of each extension. The
[current module guide](Mpst/README.md) lists the implemented entry points.

| Current or proposed namespace | What belongs there |
| --- | --- |
| `Mpst.Foundation` | Generic paths, relations, invariants, simulation, queue operations and binding lemmas justified by actual clients |
| Existing `Scoped`, `Process`, `Theory` | Classical calculus and its executable algorithms. Keep current imports stable |
| `CrashStop.Sync`, `CrashStop.Async` | Separate semantics for CONCUR22 and ECOOP23, sharing role reliability and syntax only where justified |
| `Connection`, `Refinement` | Independent theories of connection state and of knowledge and data binding |
| `Choice.SenderDriven`, `Choice.SyncMixed`, `Choice.AsyncCommit`, `Choice.AsyncCoherence` | Distinct choice disciplines, each with its own correctness criterion |
| `Comparison` | Imports the two theories being compared. Owns embeddings, erasures, simulations and counterexamples |
| `Scribble` | Optional adapters to selected theories once their target syntax and semantics are settled |

Foundations should import no concrete theory. Theories should never depend on
their comparison proofs or on the frontend. Avoid a mandatory `MPSTTheory`
class and feature flags on every constructor. A combined calculus such as crashes
with disconnection needs an explicit account of which observations distinguish
the two. No combination follows automatically from the individual theories.

## Reuse proof structure first

1. Start from [Run](Mpst/Trace.lean) and the existing synchronous
   [Invariant and TypedWith](Mpst/Process/SyncSafety.lean). Parameterise
   reachability and invariant closure by a step relation. Leave the state
   obligation, such as output compatibility or crash handling, to the client.
   Recover the existing synchronous results as an instance before migrating callers.
2. Extract finite-run simulation from [process preservation](Mpst/Process/Network.lean).
   For related process and type states, match each process step by its erased
   type step and relate the residuals. Lift this to finite paths and pull back
   type invariants. State progress reflection separately. A stuttering
   implementation can simulate finite traces and still starve a participant.
3. Add weak paths when a client has internal events. Specify visible actions,
   permitted silent prefixes and suffixes, and residual relations for each
   theorem. Keep strong bisimulation, weak correspondence, matching reducibility
   and finite trace equality distinct. For liveness, state fairness and prove
   how the simulation transports it, including the treatment of divergence.
4. Reuse [scoped terms](Mpst/Scoped.lean) where a single guard governs a
   nonempty menu and recursion is the only binder. Share renaming and
   substitution laws where possible. A guard shared by all alternatives
   cannot directly represent branch-specific peers and directions.
5. Share sequence operations and [FIFO payload mapping](Mpst/Theory/FifoSimulation.lean).
   Keep availability, capacity, queue ownership and legal transitions local.
   The classical [event subject](Mpst/Scoped/Async.lean) is one role. A
   connection handshake involves two. Parameterise independence by a supplied
   relation and prove the required commutation lemma for each calculus.

## What each theory must account for

### Crash-stop

- [CONCUR22, Definition 8 and Figure 4](https://mrg.cs.ox.ac.uk/publications/generalised-mulitparty-session-types-with-crash-stop-failures/final.pdf#page=8).
  Start bottom-up with synchronous rendezvous, a reliable-role set, stopped
  endpoints and crash handlers. Define admissibility over transitions allowed
  by the reliability assumption. Prove subject reduction and compatibility
  without requiring a global protocol. Test an unreliable peer that crashes
  while its receiver is waiting and a reliable peer for which that step is impossible.
- [ECOOP23, §§3–5](https://mrg.cs.ox.ac.uk/publications/designing-asynchronous-multiparty-protocols-with-crash-stop-failures/main.pdf#page=8).
  Distinguish an empty queue from an unavailable one. Test a send before the
  sender crashes, delivery before detection, and a send to a crashed receiver.
  Specify how process inboxes correspond to type-level queues. Prove association
  in the two directions of Theorems 11 and 12 separately. Every allowed local
  step needs a global match. Global reducibility requires some matching pair
  of steps, which does not by itself match each enabled global action.

### Explicit connections

[FASE17, Figure 3 and §3.2](https://www.doc.ic.ac.uk/~rhu/scribble/fase17-long-draft.pdf#page=8)
uses synchronised connect/accept, FIFO data transfer and unilateral disconnect
of an empty incoming queue. Represent disconnection per direction. Test half
disconnection, reconnect, inactive roles and attempted disconnect with pending
data. Distinguish bounded exploration from unbounded safety and record the
hypotheses of any theorem lifting a bounded check. A crash permanently disables
a receiver, whereas a disconnected channel can be re-established.

### Refinements

[OOPSLA20, §4](https://mrg.cs.ox.ac.uk/publications/statically-verified-refinements-for-multiparty-protocols/main.pdf#page=14)
needs scoped data variables as well as recursion binders. Prototype separate
contexts for data and recursion, with parameter signatures at recursion
binders. Model initialisation and updates explicitly. Distinguish logical facts
available through a silent prefix from values an endpoint can compute with.
Specify semantic entailment before choosing a decision procedure. A solver
integration needs a checked certificate or an explicit trust boundary.
Test a third party reasoning about a hidden payload, an illegal attempt to
transmit its value and an invariant preserved by a recursive update.

## Choice is a family of problems

Classify an example by who resolves the choice, which peers and directions can
vary, and when a commitment becomes observable. A richer merge alone cannot
supply an operational account of conflicting commitments.

| Discipline and source | Design consequence and first test |
| --- | --- |
| Sender-driven choice, [CONCUR21](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CONCUR.2021.35) and [CAV23](https://arxiv.org/abs/2305.17079) | One sender can choose different receivers. Retain the chooser and put the receiver on each alternative. Compare causality-based projection with automata synthesis plus implementability checking. Test a receiver learning the branch from different peers while an earlier message is in flight. |
| Synchronous mixed choice, [Peters and Yoshida, LICS24](https://arxiv.org/abs/2405.08104) | Allow each local alternative its own polarity and peer. Define fragments by restrictions on menus. Begin with bottom-up typing and a race between input and output. An expressiveness claim needs explicit encoding criteria, including the treatment of distribution and conflicts. |
| Asynchronous mixed choice with commitments, [Bocchi et al., OOPSLA26, §4.3](https://arxiv.org/pdf/2602.23927#page=17) | Represent distributed commitments, transient disagreement and message purging. Reproduce the paper's weak fidelity directions and residual relation. Test competing sends and check what remains queued after resolution. Distinguish the possibility of restoring consistency from inevitable convergence on every run. |
| Asynchronous mixed choice by coherence, [Barbanera and Dezani-Ciancaglini, 2026](https://arxiv.org/abs/2604.06872) | Relate a session directly to a global type using coherent communication labels and a coinductive global LTS. No projection API is required. Separate lock-freedom and orphan-message freedom from eventual reception, which the paper studies under additional conditions. |

Keep the classical directed fragment unchanged. For comparisons, use the same
small protocols across calculi and record whether the syntax admits them,
whether they typecheck and which choices remain after each prefix. In particular,
compare a decision before a common send with a decision after it. Equal visible
traces alone cannot justify moving the decision. Record the chooser and the
branching relation, and say explicitly whether commitment is observable.

## Earlier comparisons

Use these [papers](BIBLIOGRAPHY.md#earlier-foundations-and-alternatives) to
test the design on small examples before introducing shared abstractions.
The first three revisit questions that already arise in the classical calculus.

### Concurrency, choice and liveness

- **Can the two loops run independently?** For `μt. A → B: Foo. C → D: Bar. t`,
  compare a diamond of interleaved steps with Castellani, Dezani-Ciancaglini
  and Giannini's event structures. Check whether the first two Foo events
  can occur with no Bar in their causal past. In the asynchronous version
  distinguish each send from its matching receive. A commuting square alone
  does not establish independence across arbitrarily many unfoldings.
- **Must both loops eventually run?** Use van Glabbeek, Höfner and Horne's
  justness criterion on an execution containing only Foo. Identify the
  continuously available independent action. Then change C to A so the
  communications share a participant and recheck the premise. Compare the
  assumptions with the Rocq liveness work below before transferring results.
- **When may projection discard behaviour?** Castagna, Dezani-Ciancaglini
  and Padovani allow certain redundant traces to disappear. Compare their
  completeness criterion with exact trace equality on permuted independent
  actions. Separately test a choice before versus after a shared send:
  matching traces can still leave different continuations enabled.

### Inference and behavioural typing

- **What does a synthesised object certify?** Compare Lange, Tuosto and
  Yoshida's CFSM-to-global-graph construction with principal global type
  inference. Try a fork and join, record the machine hypotheses, and check
  which behaviour survives projection back to machines. Dagnino, Giannini
  and Dezani-Ciancaglini give another reason to separate inference from
  validation. Their general well-formedness conditions are undecidable.
  Keep a sound restricted checker distinct from a complete inference algorithm.
- **Which proof obligations are parameters?** Compare Igarashi and Kobayashi's
  generic π-calculus system with `TypedWith`. It parameterises subtyping as
  well as consistency. Identify where our proofs need subtyping assumptions
  beyond reduction closure. Compare the logical coherence of Carbone et al.
  with behavioural compatibility on a finite protocol. If an arbiter mediates
  the implementation, specify which of its actions are hidden.
- **Does progress survive composition?** Following Bettini et al., interleave
  two individually progressing sessions so each participant waits for input
  on one session before sending on the other. Capture the cycle in a separate
  interaction judgement. Single-session safety cannot see this dependency.

### Further extensions

| Paper | Distinguishing example |
| --- | --- |
| Bocchi et al., CONCUR 2010 | Compare the OOPSLA 2020 treatment of hidden values with history sensitivity. Separately let a sender choose a value that makes a later assertion impossible, testing temporal satisfiability. |
| Deniélou and Yoshida, POPL 2011 | Let a second worker join a role while a coordinator polls it. Separate changing membership from FASE17 connection state between fixed participants. |
| Bocchi, Yang and Yoshida, CONCUR 2014 | Give a receiver a deadline earlier than the sender's earliest send. Check delay transitions and time progress separately from untimed communication compatibility. |

## Research comparisons for the design

These are optional comparisons, independent of the implementation order below.
Start with the first three when reviewing the architecture. See the
[bibliography](BIBLIOGRAPHY.md#recent-research-comparisons) for the papers.

1. **Synthetic typing (POPL 2026).** Castro-Perez, Ferreira and Jongmans check
   individual processes against a global LTS directly. Keep local types and
   projection optional in shared interfaces. On a directed protocol, compare
   synthetic acceptance with typing against projections in both directions.
   Record the LTS well-behaviour assumptions needed for each implication.
2. **Synchronous liveness in Rocq (ITP 2026).** Compare Keskin, Yoshida and
   van Glabbeek's association via coinductive plain projection and subtyping
   with our [synchronous safety proofs](Mpst/Process/SyncSafety.lean). For
   `μt. A → B: Foo. C → D: Bar. t`, ask which fairness condition rules out
   an infinite execution serving only A and B. Prove the transfer from
   type executions to process executions separately from deadlock-freedom.
3. **Mixed-choice preciseness (ESOP 2027).** For the synchronous mixed
   calculus above, compare Masters and Yoshida's scheduler processes and
   three-party locks with our [characteristic processes](Mpst/Process/SyncCharacteristic.lean).
   Which distinguishing contexts require interleaving, creation or delegation?
   Fix the observation of failure before comparing completeness claims.
4. **Denotational reasoning (ESOP 2026).** Use McDermott and Yoshida's
   graded effects model to study one asynchronous output reordering. Identify
   which direction of subtyping correctness the argument uses. Compare it
   with the [operational counterexample](examples/AsyncPreciseness/ControlAndData.lean)
   only after aligning the process languages and observations.
5. **Probabilistic verification (POPL 2027).** Junge et al. separate
   nondeterministic scheduling from probabilistic choice. Keep distributions
   and scheduler assumptions in a dedicated model. Compare two systems with
   the same possible transitions but different branch probabilities. Which
   liveness bounds survive when the probabilities are erased?

Two further checks connect these questions to existing references. Use
[What Is a Good Projection?](https://arxiv.org/abs/2610.28525) to specify
the observation preserved by each projection, starting with the
[full-merge examples](examples/FullMerge/README.md). For
[Top-down = Bottom-up](https://arxiv.org/abs/2607.21489), check both directions. Does
projection guarantee liveness? Can we infer a principal global type for live
endpoints? The second direction needs a separate construction and proof.

## Comparison obligations to investigate

- Embed classical sessions into the all-reliable, crash-free fragment. Check
  both transition directions on the image before claiming conservativity.
- Start connection systems fully connected, without connection actions and
  with unbounded capacity. Compare with ordinary FIFO semantics. This changes
  the paper's standard disconnected initial state.
- Embed trivial refinements. Separately ask whether erasure simulates the
  refined LTS and whether erasure commutes with projection up to silent steps.
  Check whether erased branches still merge and whether hidden knowledge
  changes enabled actions.
- Embed directed menus into each relevant choice calculus. State which
  observations and queue discipline are preserved. Retain failed converses as
  checked counterexamples.
- Compare a synchronous crash-stop rendezvous with a send/receive path. State
  whether a crash may intervene and how in-flight data is observed.

## Implementation order

1. [CONCUR22 synchronous safety](Mpst/CrashStop/README.md) is implemented for one session.
   Both theories reuse local steps, endpoint typing and finite paths.
2. The all-reliable comparison covers process and type steps. Liveness and
   pure recovery under fairness remain open.
3. [ECOOP23 configurations and finite streams](Mpst/CrashStop/README.md#asynchronous-fragment) are implemented. [Subtype simulation and process preservation](Mpst/CrashStop/README.md#multiparty-protocols-and-processes) are available. The [printed pending rule](Mpst/CrashStop/PENDING.md) has a counterexample.
   The committed repair supports [general correspondence](Mpst/CrashStop/Async/Correspondence.lean)
   and [multiparty projection guarantees](Mpst/CrashStop/Async/Guarantees.lean).
4. [Explicit connections](Mpst/Connection/README.md) have scoped projection,
   bounded and unbounded reduction, and a [classical CFSM comparison](Mpst/Comparison/Connection.lean).
   Both step correspondences hold for finite sequences, periodic loops and
   [certified informed choices](Mpst/Connection/README.md#a-sufficient-fragment-for-both-directions).
   A recursive
   [counterexample](Mpst/Connection/README.md#why-the-capacity-matters) refutes
   unrestricted lifting under the draft binder policy. The default compiler
   preserves outer jumps and rejects that witness. [Prompt inputs](Mpst/Connection/Prompt.lean)
   suffice for lifting even with unbounded backlogs.
   Develop refinements independently.
5. For choice, start with sender-driven and synchronous mixed examples.
   Select the asynchronous account according to the desired theorem. Keep the
   other as a comparison target until a second implementation is justified.

When a stage starts, split it into numbered tasks in [TODO.md](TODO.md).
For each theory, record paper definitions, deliberate deviations, observation
policy, checked examples, theorem dependencies and outstanding conjectures.
