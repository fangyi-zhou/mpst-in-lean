# Bibliography

The entries link source papers to the Lean definitions, proofs and
counterexamples they informed. See the [theory guide](Mpst/README.md)
for results organised by module and the [examples index](examples/README.md)
for runnable protocols.

- [Scribble and communicating automata](#scribble-and-communicating-automata)
- [Projection and mechanisation](#projection-and-mechanisation)
- [Subtyping, merge, and expressiveness](#subtyping-merge-and-expressiveness)
- [Extension theories](#extension-theories)
- [Earlier foundations and alternatives](#earlier-foundations-and-alternatives)
- [Recent research comparisons](#recent-research-comparisons)
- [Implementation reference](#implementation-reference)

## Scribble and communicating automata

- Rumyana Neykova and Nobuko Yoshida. **Featherweight Scribble.** *Models, Languages,
  and Tools for Concurrent and Distributed Programming*, LNCS 11665, pp. 236–259, 2019.
  Grammar reference for the surface syntax and a comparison point for the separate
  desugaring into scoped global types.
  [Publisher](https://doi.org/10.1007/978-3-030-21485-2_14) ·
  [Author copy](https://mrg.cs.ox.ac.uk/publications/featherweight-scribble/paper.pdf) ·
  [Grammar](Mpst/Scribble/Syntax/Grammar.lean) ·
  [Directed choice flattening and head unfolding (§4.1)](Mpst/Scribble/Lowering/Lower.lean) ·
  [Asynchronous source rules and comparison with Figure 3 and §§4.1–4.2](Mpst/Scribble/README.md#relationship-to-featherweight-scribble) ·
  [Asynchronous lowering bisimulation](Mpst/Scribble/Semantics/Correspondence.lean) ·
  [Synchronous source semantics and bisimulation](Mpst/Scribble/Semantics/Surface.lean) ·
  [Guarded graph certificates and synchronous correspondence beyond the immediate-message clause](Mpst/Scribble/Lowering/Graph.lean) ·
  [Normalised control and core correspondence](Mpst/Scribble/Lowering/ScopedDesugaring.lean) ·
  [Guarded jump and the translation domain in Definitions 4.4 and 4.7](examples/ScribbleChoices/README.md)
- Pierre-Malo Deniélou and Nobuko Yoshida. **Multiparty Compatibility in Communicating
  Automata: Characterisation and Synthesis of Global Session Types.** ICALP 2013, LNCS
  7966, pp. 174–186. Definition 3.2 is a reference for multiparty compatibility. The
  paper also provides the comparison for endpoint automata with directed, unbounded FIFO
  queues.
  [Publisher](https://doi.org/10.1007/978-3-642-39212-2_18) ·
  [Full version](https://arxiv.org/abs/1304.1902) ·
  [Compatibility](Mpst/Theory/Cfsm/Compatibility.lean) ·
  [FIFO semantics](Mpst/Theory/Cfsm/Async.lean)
- Nobuko Yoshida, Fangyi Zhou, and Francisco Ferreira. **Communicating Finite State
  Machines and an Extensible Toolchain for Multiparty Session Types.** FCT 2021, LNCS
  12867, pp. 18–35. Describes the νScr pipeline from Scribble to global types, projected
  local types, and CFSMs. The same stage boundaries organize the Lean toolchain.
  [Publisher](https://doi.org/10.1007/978-3-030-86593-1_2) ·
  [Author copy](https://mrg.cs.ox.ac.uk/publications/communicating-finite-state-machines-and-an-extensible-toolchain-for-multiparty-session-types/main.pdf) ·
  [Document-local call expansion](Mpst/Scribble/Lowering/Calls.lean) ·
  [Scribble projection and compilation API](Mpst/Scribble/Pipeline/Compiler.lean) ·
  [Role numbering](Mpst/Scribble/Lowering/Indexed.lean) ·
  [Indexed network correspondence](Mpst/Scribble/Pipeline/Proofs.lean) ·
  [Local type and compiled CFSM bisimulation](Mpst/Theory/Cfsm/Correctness.lean)

## Projection and mechanisation

- Kohei Honda, Nobuko Yoshida, and Marco Carbone. **Multiparty Asynchronous Session
  Types.** POPL 2008, pp. 273–284. Expanded in *Journal of the ACM* 63(1), article 9,
  2016. The original global and local type framework provides the baseline for plain
  projection and the Two Buyer example.
  [Conference paper](https://doi.org/10.1145/1328438.1328472) ·
  [Journal article](https://doi.org/10.1145/2827695) ·
  [Two Buyer](examples/TwoBuyer/README.md) ·
  [Scoped plain projection and synchronous correspondence](Mpst/Scoped/Projection/Plain.lean)
- David Castro-Perez, Francisco Ferreira, Lorenzo Gheri, and Nobuko Yoshida. **Zooid: A
  DSL for Certified Multiparty Computation.** PLDI 2021, pp. 237–251. Its mechanised
  asynchronous semantics and runtime projection informed ready and pending choices,
  queue projection, and the endpoint correspondence proofs.
  [Publisher](https://doi.org/10.1145/3453483.3454041) ·
  [Full version](https://arxiv.org/abs/2103.10269) ·
  [Async semantics](Mpst/Scoped/Async/Semantics.lean) ·
  [Queue projection](Mpst/Scoped/Async/Projection/Queue.lean) ·
  [Global and local FIFO trace correspondence](Mpst/Scoped/Async/Projection/Completeness.lean)
- Alceste Scalas and Nobuko Yoshida. **Less Is More: Multiparty Session Types
  Revisited.** *Proceedings of the ACM on Programming Languages* 3 (POPL), article 30,
  2019. Definitions 4.1 and 4.4 motivate the
  [synchronous safety predicate and session typing](Mpst/Process/Sync/Safety.lean).
  Lean checks a single fixed-role session with exact payload signatures and
  unfolds recursion inside local transitions. The predicate applies at session
  composition. The calculus has no nested session restriction or delegation.
  [Publisher](https://doi.org/10.1145/3290343) ·
  [Author copy](https://www.doc.ic.ac.uk/~ascalas/papers/scalas-yoshida-popl19.pdf)
- Rupak Majumdar, Madhavan Mukund, Felix Stutz, and Damien Zufferey. **Generalising
  Projection in Asynchronous Multiparty Session Types.** CONCUR 2021, LIPIcs 203,
  35:1–35:24. A causality-based comparison point for protocols whose projections can
  exploit information about messages in transit.
  [Open proceedings](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CONCUR.2021.35)
- Elaine Li, Felix Stutz, Thomas Wies, and Damien Zufferey. **Complete Multiparty
  Session Type Projection with Automata.** CAV 2023, LNCS 13966, pp. 350–373. Separates
  endpoint synthesis from implementability checking and provides a completeness
  benchmark for automata-based projection.
  [Publisher](https://link.springer.com/chapter/10.1007/978-3-031-37709-9_17) ·
  [Full version](https://arxiv.org/abs/2305.17079)
- Dawit Tirore, Jesper Bengtson, and Marco Carbone. **A Sound and Complete Projection
  for Global Types.** *Journal of Automated Reasoning* 69(2), article 14, 2025. A
  mechanised reference for coinductive plain projection and its decidability.
  [Publisher](https://link.springer.com/article/10.1007/s10817-025-09726-9)
- Dawit Tirore, Jesper Bengtson, and Marco Carbone. **Multiparty Asynchronous Session
  Types: A Mechanised Proof of Subject Reduction.** ECOOP 2025, LIPIcs 333, 31:1–31:30.
  A Coq comparison for the hypotheses and proof structure of subject reduction in
  asynchronous MPST.
  [Open proceedings](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2025.31)
- Jake Masters and Nobuko Yoshida. **What Is a Good Projection? Correctness and
  Separation Results of End-Point Projections.** arXiv:2610.28525, 2026. Definitions 4.5
  and 4.7 give the full coinductive merge and projection used in the comparison. The
  Lean examples check the finite-trace consequences of a hidden cycle and of pruning an
  output.
  [Preprint](https://arxiv.org/abs/2610.28525) ·
  [Checked examples](examples/FullMerge/README.md)

## Subtyping, merge, and expressiveness

- Fangyi Zhou. **Revisiting merging in multiparty session types.** Unpublished
  manuscript, 2026. The derived half merge preserves output labels and recursively
  merges their continuations. The greatest-lower-bound specification and the
  finite-graph construction are direct references for Lean's half-merge solver.
  [Half subtyping](Mpst/Scoped/Subtyping/HalfSubtyping.lean) ·
  [Half-merge solver](Mpst/Scoped/Merge/Solver.lean) and [greatest-lower-bound proof](Mpst/Scoped/Merge/RegularMerge.lean)
- Pierre-Malo Deniélou, Nobuko Yoshida, Andi Bejleri, and Raymond Hu. **Parameterised
  Multiparty Session Types.** *Logical Methods in Computer Science* 8(4), article 6,
  2012. Definition 3.1 is a reference for the conservative inductive full merge used as
  a comparison for the shared-send regression.
  [Open journal article](https://lmcs.episciences.org/924) ·
  [Regression tests](Tests.lean)
- Silvia Ghilezan, Svetlana Jakšić, Jovanka Pantović, Alceste Scalas, and Nobuko
  Yoshida. **Precise Subtyping for Synchronous Multiparty Sessions.** *Journal of
  Logical and Algebraic Methods in Programming* 104, pp. 127–173, 2019.
  Definition 3.15 gives the structural subtyping rules. Section 4 characterizes
  operational preciseness through safe replacement and characteristic multiparty
  contexts.
  [Publisher](https://doi.org/10.1016/j.jlamp.2018.12.002) ·
  [Author copy](https://mrg.cs.ox.ac.uk/publications/precise_subtyping_for_synchronous_multiparty_sessions/paper.pdf) ·
  [Lean synchronous subtyping](Mpst/Scoped/Subtyping/SyncSubtyping.lean) ·
  [Lean operational preciseness](Mpst/Process/Sync/Failure.lean)
- Silvia Ghilezan, Jovanka Pantović, Ivan Prokić, Alceste Scalas, and Nobuko Yoshida.
  **Precise Subtyping for Asynchronous Multiparty Sessions.** POPL 2021. Expanded in
  *ACM Transactions on Computational Logic* 24(2), article 14, 2023. Definition 3.2 gives the
  linear-path anticipation rules and their action-set condition. Definition 3.7 specifies
  the asynchronous subtyping relation through path refinement. The FIFO model
  uses Definition 4.4 for liveness and the communication-error cases of
  Table 3. The Lean deadlock predicate requires empty queues on the channels
  participants are currently awaiting. This covers the output barrier after
  deferred inputs from other peers in the proof of Proposition C.23.
  The checked witness also permits buffered sends anticipated from later rounds.
  The Lean path relation `Refines` matches equal payload signatures.
  The journal association development below extends it to `RefinesSubsort`.
  Proposition B.6 motivates the soundness argument. Lean constructs a single-input pruning
  from fair reference runs with fixed peer output choices. FIFO replay then
  shows that the selected refinement covers the replacement trace and transfers
  liveness to the replacement. Every well-typed replacement by a subtype
  preserves fair process liveness in an accepting context. With distinct peers,
  fair process liveness rules out every reachable communication error. Lean
  verifies a non-subtype that satisfies finite-error replacement in every accepting
  context. The candidate has an input branch that keeps an old message locally
  readable. Every live accepting context excludes the label that selects that
  branch. A characteristic context distinguishes the same pair by fair liveness.
  Starting with empty queues, a well-typed replacement leaves the old message
  permanently buffered. The proof uses the fact that a passive replacement's
  consumed and queued messages on each incoming channel form a prefix of a
  receive sequence of the live reference. Lean proves fair-liveness preciseness
  when every maximal path of the expected endpoint is finite and receive-only.
  The characteristic context selects a path of the expected endpoint and
  matches receives until the candidate terminates, an input is blocked,
  or an unsolicited send leaves an orphan. The candidate may send, branch,
  or recurse. For a finite linear tester with sends, an output sequence
  outside the permitted FIFO prefix prevents drainage in every continuation
  and gives a concrete process liveness failure. This includes a send with no
  legal match after a finite matched prefix. Lean proves fair-liveness
  preciseness for finite linear expected endpoints with both directions,
  against arbitrary validated candidates.
  Appendix C.2 motivates regular witnesses. The Lean example checks a
  missing-input refutation that agrees with valid refinements to arbitrary finite depth.
  The regularization lemma preserves any prescribed finite menu prefix together
  with action-absence constraints chosen separately at each branch cut. Lean
  also checks that every regularized path can keep its finite prefix and
  use only suffix action keys that coexist on some original suffix. The
  resulting characteristic tester can use a different covering suffix for
  each path. Each failed linear refinement has finite prefix observations
  and suffix action-absence constraints sufficient to preserve the failure. When each pruning has finitely
  many maximal paths, common finite cuts give finite graph witnesses of
  non-subtyping. A checked three-state graph has two endpoints that fail
  asynchronous subtyping. For every pair of their prunings, uniform finite
  cuts fail to preserve all the path refutations under these suffix restrictions.
  The graph still gives a fair FIFO liveness counterexample by using its
  reified expected endpoint as the characteristic tester. More generally,
  Lean proves fair-liveness preciseness when all reachable candidate output
  menus and expected input menus are singletons, with arbitrary branching
  in the other directions. The two-state alternating output example
  also checks a limit of syntax-directed process typing. Every finite
  prefix has a typed implementation, while every typed process at the
  recursive endpoint eventually repeats one send. A separate control and data
  example compares two send-only endpoints. Alternating control labels refute
  subtyping, while eventually constant control streams have matching FIFO
  projections and refine the scheduler. Every program typed at the producer
  eventually repeats one control label. Lean proves that the producer
  preserves fair FIFO liveness in every accepting context, including for
  arbitrary queues admitted by the context. This refutes general
  operational completeness for the repository’s syntax-directed typing.
  In a separate send-only comparison, the expected endpoint uses one
  control stream to check the even and odd positions of a second stream.
  The producer duplicates its bits on both channels. Exactly the words
  satisfying the Thue–Morse recurrence refute the comparison. Such words
  are never eventually periodic, so all finite-graph output prunings
  have matching paths, even with arbitrary input prunings. Lean proves
  the result for scoped endpoints and rules out any fixed finite output
  cut with suffix action-set restrictions for this pair.
  For finite, label-deterministic source graphs, a refuting pair admits a
  finite-state output policy exactly when there is a refuting pair with
  finitely many reachable output continuations after normalization. The
  input pruning can remain arbitrary.
  [Conference paper](https://doi.org/10.1145/3434297) ·
  [Journal article](https://doi.org/10.1145/3568422) ·
  [Preprint](https://arxiv.org/abs/2010.13925) ·
  [Lean SISO refinement](Mpst/Scoped/Async/Subtyping/Refinement.lean) ·
  [Lean asynchronous subtyping](Mpst/Scoped/Async/Subtyping/Definition.lean) ·
  [Lean decomposition existence](Mpst/Scoped/Async/Subtyping/Decomposition.lean) ·
  [Lean preservation of ordered prunings by graph reification](Mpst/Scoped/Async/Subtyping/RegularDecomposition.lean) ·
  [Lean preservation of ordered input and output prunings by control graph compilation](Mpst/Scoped/Pruning/CompiledPruning.lean) ·
  [Lean regular prunings that preserve prefixes and action absence](Mpst/Scoped/Async/Pruning/Avoiding.lean) ·
  [Lean regular pruning under finite-state action-key safety constraints](Mpst/Scoped/Async/Pruning/Monitor.lean) ·
  [Lean regularization under suffix action-set restrictions and the finite-output criterion](Mpst/Scoped/Async/Pruning/Support.lean) ·
  [Lean pruning, structural variance, and maximal matching through a pruning](Mpst/Scoped/Async/Pruning/Properties.lean) ·
  [Lean finite refinement refutations](Mpst/Scoped/Async/Subtyping/Refutation.lean) ·
  [Lean classification of terminal failures](Mpst/Scoped/Async/Failure.lean) ·
  [Lean preservation of linear refutations](Mpst/Scoped/Async/Subtyping/RefutationPrefix.lean) ·
  [Lean regular refutation witnesses for finite path families](Mpst/Scoped/Async/Subtyping/RegularRefutation.lean) ·
  [Lean counterexamples for finite prefixes and common cuts](examples/AsyncPreciseness/Refinement.lean) ·
  [Lean counterexample to regular output refutations](examples/AsyncPreciseness/NonregularOutput.lean) ·
  [Explanation of the nonregular witness and Theorem C.13](examples/AsyncPreciseness/NonregularOutput.md) ·
  [Lean two-state alternating pruning and its typed implementation limit](examples/AsyncPreciseness/OutputPolicy.lean) ·
  [Lean counterexample to general operational completeness for fair FIFO liveness](examples/AsyncPreciseness/ControlAndData.lean) ·
  [Lean finite anticipation and send-only refinement from FIFO channel projections](Mpst/Scoped/Async/Subtyping/ChannelOrder.lean) ·
  [Lean action streams of fair runs](Mpst/Scoped/Async/Execution/Trace.lean) ·
  [Lean fair rescheduling of FIFO products with observed endpoints](Mpst/Scoped/Async/Execution/FairReplay.lean) ·
  [Lean fair rendezvous with unrelated buffered channels](Mpst/Scoped/Async/Execution/FairRendezvous.lean) ·
  [Lean FIFO reordering, receive deferral, and first-message cancellation](Mpst/Theory/Fifo/QueueReplay.lean) ·
  [Lean matched prefixes, finite refinement, and receive-only obstructions](Mpst/Scoped/Async/Execution/MatchedPrefix.lean) ·
  [Lean finite receive-only operational preciseness](Mpst/Process/Async/Preciseness/FiniteReceive.lean) ·
  [Lean finite linear corollary of recursion-free preciseness](Mpst/Process/Async/Preciseness/FiniteLinear.lean) ·
  [Lean fair-liveness preciseness for recursion-free branching expected endpoints](Mpst/Process/Async/Preciseness/FiniteBranching.lean) ·
  [Lean separating testers, output policies, and preciseness for finite path families or singleton resolved menus](Mpst/Process/Async/Preciseness/RecursiveRefutation.lean) ·
  [Lean FIFO replay of finite SISO prefixes](Mpst/Scoped/Async/Execution/FiniteReplay.lean) ·
  [Lean buffered replay of prefixes of FIFO executions](Mpst/Scoped/Async/Execution/Replay.lean) ·
  [Lean cofinality of compatible prefixes and maximal replacement paths in fair runs](Mpst/Scoped/Async/Execution/FairPrefix.lean) ·
  [Lean characteristic FIFO rounds](Mpst/Scoped/Characteristic/FairRound.lean) ·
  [Characteristic rounds](Mpst/Scoped/Characteristic/Replay/FifoRounds.lean) and [per-channel receive prefixes of linear testers](Mpst/Scoped/Characteristic/Replay/FifoTrace.lean) ·
  [Lean reflection of peer steps to tester branches](Mpst/Scoped/Characteristic/Boundary.lean) ·
  [Lean fair relay normalization and common continuation after peer contact](Mpst/Scoped/Characteristic/Replay/Relay.lean) ·
  [Lean characteristic round extraction from a live replacement execution](Mpst/Scoped/Characteristic/Replay/ContactReplay.lean) ·
  [Lean recursive tester rounds, common maximal contact path, complete peer traces and coverage of hole sends](Mpst/Scoped/Characteristic/Replay/Prefix.lean) ·
  [Lean causal receive enabling and coverage of the complete hole trace, including receive-only suffixes](Mpst/Scoped/Characteristic/Replay/Hole.lean) ·
  [Lean assembly of recursive rounds into an infinite FIFO execution preserving each role’s path and queued-message delivery](Mpst/Scoped/Characteristic/Replay/Infinite.lean) ·
  [Lean equal send and receive prefixes and pair cancellation in infinite FIFO executions](Mpst/Theory/Fifo/QueueExecution.lean) ·
  [Lean path projections of FIFO executions and exact decomposition at finite cuts](Mpst/Scoped/Fifo/FifoExecutionPath.lean) ·
  [Lean common branch sequence, exact peer FIFO traces, and terminal drainage for a recursion-free branching tester](Mpst/Scoped/Characteristic/Replay/Finite.lean) ·
  [Lean SISO refinement from finite drained traces and infinite FIFO executions with eventual delivery](Mpst/Scoped/Characteristic/Replay/ContactMatching.lean) ·
  [Lean SISO refinement for live recursive characteristic tests with finite or infinite paths](Mpst/Scoped/Characteristic/Replay/TestRefinement.lean) ·
  [Termination and signature mismatches](Mpst/Process/Async/Preciseness/Mismatch.lean), [replay](Mpst/Process/Async/Preciseness/Replay.lean) and [pending-output deadlock](Mpst/Process/Async/Preciseness/Failure.lean) ·
  [Lean peer replay to starvation or an orphan after replacement termination](Mpst/Process/Async/Preciseness/TerminatedReplay.lean) ·
  [Lean channel-action absence in characteristic peers](Mpst/Scoped/Characteristic/Absence.lean) ·
  [Lean liveness of characteristic sessions](Mpst/Scoped/Characteristic/Liveness.lean) ·
  [Lean recursion-free representations of unfolded prunings](Mpst/Scoped/Pruning/RecursionFreePruning.lean) ·
  [Lean acceptance of characteristic contexts and finite single-input testers](Mpst/Process/Async/Preciseness/Characteristic.lean) ·
  [Lean pruning along unbounded runs](Mpst/Scoped/Async/Pruning/Schedule.lean) ·
  [Lean realization of FIFO type errors](Mpst/Process/Async/TypeError.lean) ·
  [Lean FIFO liveness](Mpst/Theory/Fifo/Liveness.lean) ·
  [Lean queued-message progress under cofinal channel counts](Mpst/Theory/Fifo/LivenessTransfer.lean) ·
  [Lean FIFO liveness transfer along aligned SISO paths for abstract endpoint transitions](Mpst/Scoped/Async/Execution/Liveness.lean) ·
  [Lean fair alignment from compatible reference paths of observed endpoints](Mpst/Scoped/Async/Subtyping/PeerAlignment.lean) ·
  [Lean fair scheduling of observed endpoints with a common deterministic peer output policy](Mpst/Scoped/Async/Pruning/OutputPolicy.lean) ·
  [Lean finite peer replay, input determinacy under refinement, and peer alignment](Mpst/Scoped/Async/Subtyping/PeerExtension.lean) ·
  [Lean single-input pruning and fair realization of its maximal paths for observed endpoints](Mpst/Scoped/Async/Pruning/Input.lean) ·
  [Lean FIFO liveness transfer between process executions and their typed erasures](Mpst/Process/Async/Execution.lean) ·
  [Lean replacement and errors](Mpst/Process/Async/Preciseness/Definition.lean) ·
  [Lean fair-liveness preservation under asynchronous subtyping for observed endpoints](Mpst/Scoped/Async/Subtyping/Soundness.lean) ·
  [Lean safe and live replacement by subtypes and liveness from executed send paths](Mpst/Process/Async/Safety.lean) ·
  [Lean FIFO liveness under synchronous refinement](Mpst/Process/Async/SynchronousRefinement.lean) ·
  [Lean realization of finite FIFO errors and buffer drainage failures](Mpst/Process/Async/Realization.lean) ·
  [Lean typed implementations of selected output prunings](Mpst/Process/Sync/Tests.lean) ·
  [Lean typed realization of bounded unfolded output prunings](Mpst/Process/Async/Pruning/BoundedOutputPruning.lean) ·
  [Lean typed continuations that preserve action absence at the cuts of an unfolded output pruning](Mpst/Process/Async/Pruning/OutputPruningCut.lean) ·
  [Lean recovery of maximal process paths from erased FIFO executions](Mpst/Process/Async/ExecutionPath.lean) ·
  [Lean extraction of typed output policies preserving action absence](Mpst/Process/Async/Pruning/AvoidingOutputPolicy.lean) ·
  [Lean lost-action refutation, finite-error counterexample, and fair liveness witness](examples/AsyncPreciseness/BranchAbsence.lean)
- Elaine Li, Felix Stutz, and Thomas Wies. **Deciding Subtyping for Asynchronous
  Multiparty Sessions.** ESOP 2024, LNCS 14576, pp. 176–205. Gives an automata-based
  account of safe substitution and subprotocol fidelity to compare with the exact
  finite-trace contract of this project.
  [Publisher](https://link.springer.com/chapter/10.1007/978-3-031-57262-3_8) ·
  [Preprint](https://arxiv.org/abs/2401.16395)
- Burak Ekici and Nobuko Yoshida. **Completeness of Asynchronous Session Tree
  Subtyping in Coq.** ITP 2024, LIPIcs 309, article 13. Formalises the
  equivalence between failure of subtyping and its explicit negation using
  coinductive SO and SI witnesses.
  [Paper](https://doi.org/10.4230/LIPIcs.ITP.2024.13) ·
  [Coq theorem](https://github.com/ekiciburak/async-mpst-st/blob/66d52113bde90b4493b4ed3535d9c3f1e436968d/completeness/completeness.v#L18-L25) ·
  [Relation to the Lean counterexample](examples/AsyncPreciseness/NonregularOutput.md#effect-on-the-completeness-argument)
- Burak Ekici and Nobuko Yoshida. **Formalising Asynchronous Session
  Subtyping.** *ACM Transactions on Computational Logic* 27(3), article 18,
  2026. Expands the Coq development. Definition 4.5 permits coinductive SO
  and SI witnesses, and Corollary 5.2 identifies explicit refutation with
  logical negation of the local subtype judgment.
  [Publisher](https://doi.org/10.1145/3815176) ·
  [Author manuscript](https://mrg.cs.ox.ac.uk/publications/formalising-asynhronous-session-subtyping/main.pdf) ·
  [Coq artifact](https://doi.org/10.5281/zenodo.18268293)
- Thien Udomsrirungruang and Nobuko Yoshida. **Top-Down or Bottom-Up? Complexity
  Analyses of Synchronous Multiparty Session Types.** *Proceedings of the ACM on
  Programming Languages* 9 (POPL), 2025, pp. 1040–1071. Definition 4.23 and the
  graph-based complexity analysis provide comparison points for the subset projection
  and finite merge solver.
  [Publisher](https://doi.org/10.1145/3704872) ·
  [Full version](https://arxiv.org/abs/2411.07452) ·
  [Graph projection](Mpst/Scoped/Projection/Graph.lean)
- Kai Pischke and Nobuko Yoshida. **Asynchronous Global Protocols, Precisely.**
  *Components Operationally: Reversibility and System Engineering* (COORDINATION
  2025), LNCS 16065, pp. 116–133. Extended abstract of the top-down
  association results developed in the 2026 journal article.
  [Author copy](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely/main.pdf)
- Kai Pischke, Jake Masters, and Nobuko Yoshida. **Asynchronous Global
  Protocols, Precisely.** *Information and Computation* 312, article 105501,
  2026. Applies Ghilezan et al.'s local subtyping relation to a top-down
  system with a global runtime semantics, coinductive full-merge projection
  of endpoint and queue types, and operational correspondence for associated
  contexts. Its liveness argument invokes downward closure under subtyping
  from the 2023 TOCL article. The journal allows covariant queue payloads,
  so the use of the 2023 result, which assumes congruent queues, needs an
  additional argument.
  [Publisher](https://doi.org/10.1016/j.ic.2026.105501) ·
  [Journal manuscript](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely-journal/main.pdf) ·
  [Lean global transitions for their asynchronous association](Mpst/Scoped/Async/Association/Step.lean) ·
  [Lean embedding of the existing asynchronous semantics](Mpst/Scoped/Async/Association/Context/Embedding.lean) ·
  [Lean examples of anticipation and nondeterminism](examples/AsyncAssociation/GlobalStep.lean) ·
  [Lean equivalence of sender queues and channel FIFOs](Mpst/Scoped/Async/Association/Queues/Congruence.lean) ·
  [Lean FIFO projection along journal runs](Mpst/Scoped/Async/Association/Queues/Projection.lean) ·
  [Lean en-route counts](Mpst/Scoped/Async/Association/Queues/Counting.lean) ·
  [Lean en-route message depth and its transition bound](Mpst/Scoped/Async/Association/Queues/MessageDepth.lean) ·
  [Participant depth and transition bounds](Mpst/Scoped/Async/Association/Queues/Depth.lean) and [balancedness](Mpst/Scoped/Async/Association/Queues/Balanced.lean) ·
  [Lean coinductive full merge](Mpst/Scoped/Merge/CoinductiveMerge.lean) ·
  [Lean correspondence with executable graph merge](Mpst/Scoped/Merge/CoinductiveGraphMerge.lean) ·
  [Lean journal endpoint and queue projection, including sender FIFO transport](Mpst/Scoped/Async/Association/Projection/Definition.lean) ·
  [Lean distinct-label invariant for projected trees](Mpst/Scoped/Async/Association/Projection/Labels.lean) ·
  [Lean correspondence with executable source projection and initial association](Mpst/Scoped/Async/Association/Initial.lean) ·
  [Lean projection examples](examples/AsyncAssociation/Projection.lean) ·
  [Lean typing contexts and transitions](Mpst/Scoped/Async/Association/Context/Syntax.lean) ·
  [Lean association and idle extra entries](Mpst/Scoped/Async/Association/Definition.lean) ·
  [Extra-role counterexample to printed completeness](examples/AsyncAssociation/ExtraContextRole.md) ·
  [Lean pathwise subtyping inversion](Mpst/Scoped/Async/Association/Inversion.lean) ·
  [Lean receive contexts and residual subtyping](Mpst/Scoped/Async/Association/Receive/Context.lean) ·
  [Lean receive removal through coinductive full merge](Mpst/Scoped/Async/Association/Receive/Merge.lean) ·
  [Lean finite input contexts from subtyping](Mpst/Scoped/Async/Association/Context/Input.lean) ·
  [Lean matching global receives](Mpst/Scoped/Async/Association/Receive/Step.lean) ·
  [Lean receiver projection after a global receive](Mpst/Scoped/Async/Association/Receive/ReceiverProjection.lean) ·
  [Lean association completeness for receives](Mpst/Scoped/Async/Association/Receive/Preservation.lean) ·
  [Lean projection and queue preservation for other roles during a receive](Mpst/Scoped/Async/Association/Receive/Projection.lean) ·
  [Lean finite contexts for selected outputs](Mpst/Scoped/Async/Association/Context/Output.lean) ·
  [Lean matching global sends with the actual payload](Mpst/Scoped/Async/Association/Send/Step.lean) ·
  [Lean structural widening of asynchronous subtyping](Mpst/Scoped/Async/Association/Variance/SubtypingTransport.lean) ·
  [Lean sender projection through pending messages and association preservation given the residual sender](Mpst/Scoped/Async/Association/Send/Projection.lean) ·
  [Lean projection and association for roles outside an anticipated send](Mpst/Scoped/Async/Association/Send/Other.lean) ·
  [Lean receiver projection and association across anticipated sends](Mpst/Scoped/Async/Association/Receive/ReceiverSend.lean) ·
  [Lean example of a matched send and final receive](examples/AsyncAssociation/ReceivePreservation.lean) ·
  [Lean send cancellation with continuation-sensitive branch exclusions](Mpst/Scoped/Async/Association/Send/Context.lean) ·
  [Lean lifting of sender cancellation through visible ready choices](Mpst/Scoped/Async/Association/Send/Choice.lean) ·
  [Lean lifting of sender cancellation through hidden ready choices](Mpst/Scoped/Async/Association/Send/Merge.lean) ·
  [Lean finite replay of SISO refinement prefixes from bounded choices](Mpst/Scoped/Async/Subtyping/RefinementReplay.lean) ·
  [Lean stability of selected-output matches under bounded pruning agreement](Mpst/Scoped/Async/Association/Context/MatchReplay.lean) ·
  [Lean compactness of finite pruning prefixes](Mpst/Scoped/Async/Pruning/Compact.lean) ·
  [Lean uniform bound on selected-output matches from subtyping](Mpst/Scoped/Async/Association/Send/Bounds.lean) ·
  [Lean send and general association completeness with idle extra entries and payload subsorting](Mpst/Scoped/Async/Association/Completeness.lean) ·
  [Lean leading pending prefixes and projected FIFO heads](Mpst/Scoped/Async/Association/Projection/Frontier.lean) ·
  [Lean initial actions of subtypes at a pending prefix](Mpst/Scoped/Async/Association/Liveness/Enabled.lean) ·
  [Lean proof that projected endpoint actions address distinct peers](Mpst/Scoped/Async/Association/Projection/Peers.lean) ·
  [Lean association soundness and context progress](Mpst/Scoped/Async/Association/Soundness.lean) ·
  [Lean replay of maximal context executions](Mpst/Scoped/Async/Association/Execution.lean) ·
  [Lean waiting-message depth and FIFO head transfer](Mpst/Scoped/Async/Association/Liveness/QueueProgress.lean) ·
  [Lean fair progress of structurally associated heads](Mpst/Scoped/Async/Association/Liveness/HeadProgress.lean) ·
  [Lean queue and input liveness along structurally associated executions](Mpst/Scoped/Async/Association/Liveness/Definition.lean) ·
  [Lean preservation of structural subtyping across matched sends and receives](Mpst/Scoped/Async/Association/StructuralPreservation.lean) ·
  [Lean liveness of journal and executable full projections](Mpst/Scoped/Async/Association/Liveness/Projection.lean) ·
  [Lean safety and deadlock-freedom of asynchronously associated contexts](Mpst/Scoped/Async/Association/Context/Properties.lean) ·
  [Lean safety and liveness under sender-queue congruence](Mpst/Scoped/Async/Association/Context/Congruence.lean) ·
  [Lean liveness transfer for covariantly narrowed initial FIFO payloads](Mpst/Scoped/Async/Association/Liveness/Queues.lean) ·
  [Lean erasure of payloads from asynchronous subtyping](Mpst/Scoped/Async/Association/Projection/PayloadErasure.lean) ·
  [Lean fair execution and liveness transfer through payload erasure](Mpst/Scoped/Async/Association/Context/Erasure.lean) ·
  [Lean typed replay and preservation of liveness by erasure](Mpst/Scoped/Async/Association/Context/ErasureReplay.lean) ·
  [Lean erasure of payloads from scoped syntax and its subtyping judgements](Mpst/Scoped/Projection/PayloadErasure.lean) ·
  [Lean fair-liveness transport across endpoint representations](Mpst/Scoped/Async/Association/Context/EndpointMap.lean) ·
  [Lean fair execution and liveness correspondence between total journal contexts and FIFO products](Mpst/Scoped/Async/Association/Configuration.lean) ·
  [Lean termination of omitted roles and fair-liveness correspondence for completed journal contexts](Mpst/Scoped/Async/Association/Completion.lean) ·
  [Lean replacement with payload variance and queue covariance in observed journal contexts](Mpst/Scoped/Async/Association/Variance/Definition.lean) ·
  [Lean fair-liveness preservation under asynchronous replacement in partial journal contexts](Mpst/Scoped/Async/Association/Variance/Partial.lean) ·
  [Lean safety, deadlock freedom, and fair liveness of asynchronously associated journal contexts](Mpst/Scoped/Async/Association/Liveness/Observed.lean) ·
  [Lean safety, deadlock freedom, and liveness of executable projections refined by payload-variant subtypes](Mpst/Scoped/Async/Association/Variance/Scoped.lean) ·
  [Lean top-down process typing at equality payloads](Mpst/Process/Async/Preciseness/TopDown.lean) ·
  [Lean value-level payload subsorting and process-to-context transitions](Mpst/Process/Async/Variance.lean) ·
  [Lean fair execution and process liveness with payload subsorting](Mpst/Process/Async/VarianceExecution.lean) ·
  [Lean variance-aware top-down process typing, subject reduction and session fidelity](Mpst/Process/Async/Preciseness/TopDownVariance.lean) ·
  [Lean concrete value coercion and anticipated process send examples](examples/AsyncAssociation/PayloadBranching.lean) ·
  [Lean derivation of finite cancellation from bounded selected-output matches](Mpst/Scoped/Async/Association/Send/BoundedOutput.lean) ·
  [Lean lifting finite send cancellation to a global step and residual sender projection](Mpst/Scoped/Async/Association/Send/Lifting.lean) ·
  [Counterexample to a common retained output context](examples/AsyncAssociation/OutputInversion.md) ·
  [Counterexample to completeness with branch-dependent payload sorts](examples/AsyncAssociation/PayloadBranching.md) ·
  [Lean queue and action subtyping](Mpst/Scoped/Async/Association/Variance/Subsort.lean) ·
  [Lean SISO refinement and local subtyping with payload variance](Mpst/Scoped/Async/Association/Variance/LocalSubtyping.lean) ·
  [Relation to the regular-witness counterexample](examples/AsyncPreciseness/NonregularOutput.md#the-later-top-down-result)
- Kai Pischke and Nobuko Yoshida. **Top-down = Bottom-up: Sound and Complete
  Characterisations of Liveness by Multiparty Global Protocols.** *Proceedings of the
  ACM on Programming Languages* 10 (OOPSLA), article 406, 2026. A comparison point for
  principal global-type inference and equivalence of top-down and bottom-up typability
  for liveness.
  [Publisher](https://doi.org/10.1145/3839538) ·
  [Author page](https://mrg.cs.ox.ac.uk/publications/top-down-bottom-up-sound-and-complete-characterisations-of-liveness-by-multiparty-global-protocols/)

## Extension theories

These are design references for the [extensions plan](EXTENSIONS.md).
The sender-driven choice papers by Majumdar et al. and Li et al. are listed
under [projection and mechanisation](#projection-and-mechanisation).

- Adam D. Barwell, Alceste Scalas, Nobuko Yoshida, and Fangyi Zhou.
  [Generalised Multiparty Session Types with Crash-Stop Failures](https://mrg.cs.ox.ac.uk/publications/generalised-mulitparty-session-types-with-crash-stop-failures/final.pdf).
  CONCUR 2022. [Synchronous reductions](Mpst/CrashStop/Sync/Semantics.lean)
  and [parametric safety](Mpst/CrashStop/Sync/Safety.lean) specialise Definitions
  7–8 to one session with exact payload sorts. See the
  [classical comparison](Mpst/CrashStop/Sync/Classical.lean) and
  [scope](Mpst/CrashStop/README.md).
- Adam D. Barwell, Ping Hou, Nobuko Yoshida, and Fangyi Zhou.
  [Designing Asynchronous Multiparty Protocols with Crash-Stop Failures](https://mrg.cs.ox.ac.uk/publications/designing-asynchronous-multiparty-protocols-with-crash-stop-failures/main.pdf).
  ECOOP 2023. [Configuration semantics](Mpst/CrashStop/Async/Core/Semantics.lean)
  and [safety and fairness](Mpst/CrashStop/Async/Safety/Definition.lean) follow §4.
  [Association](Mpst/CrashStop/Async/Association/Association.lean) and
  [properties by projection](Mpst/CrashStop/Async/Safety/Properties.lean) cover the
  [finite stream fragment](Mpst/CrashStop/README.md#asynchronous-fragment).
  See also [general projection](Mpst/CrashStop/Async/Projection/Projection.lean),
  [role removal and contexts](Mpst/CrashStop/Async/Core/Runtime.lean),
  [subtype association](Mpst/CrashStop/Async/Core/Subtyping.lean) and
  [process preservation](Mpst/CrashStop/Async/Process/Syntax.lean).
  [Process fidelity](Mpst/CrashStop/Async/Safety/Fidelity.lean) and [fair path transfer](Mpst/CrashStop/Async/Safety/Transfer.lean)
  state the extra hypotheses for the single-session model.
  The [pending-send witness](Mpst/CrashStop/PENDING.md) discusses Figure 7
  and Definition 10, also in the [extended version](https://arxiv.org/abs/2305.06238).
  The [general correspondence proof](Mpst/CrashStop/Async/Correspondence/Forward.lean)
  uses the [revised pending rule and association](Mpst/CrashStop/PENDING.md#committed-runtime-semantics).
  The [multiparty projection guarantees](Mpst/CrashStop/Async/Safety/Guarantees.lean)
  establish safety, deadlock freedom and fair liveness under that repair.
- Adam D. Barwell, Ping Hou, Nobuko Yoshida, and Fangyi Zhou.
  [Crash-Stop Failures in Asynchronous Multiparty Session Types](https://lmcs.episciences.org/15526).
  LMCS 21(2), article 5, 2025. The [theorem map](Mpst/CrashStop/LMCS.md)
  covers the proof dependencies, [role annotations](Mpst/CrashStop/Async/Core/Annotations.lean)
  and [NBAC case study](examples/CrashStop/NBAC.lean).
  [Live local types](Mpst/CrashStop/Async/Journal/Merge.lean)
  model the merge and subtyping rules of §4.1. See the
  [analysis of Lemmas 4.6–4.8](Mpst/CrashStop/README.md#journal-merge-laws)
  and [checked counterexamples](examples/CrashStop/JournalMerge.lean).
  [Session typing](Mpst/CrashStop/Async/Process/Session.lean) covers Theorems 5.2, 5.3 and 5.5.
  [Session liveness](Mpst/CrashStop/Async/Process/Liveness.lean) adapts
  Definition 5.6 and Theorem 5.7 to the [committed model](Mpst/CrashStop/README.md#session-liveness-with-crashes).
- Raymond Hu and Nobuko Yoshida.
  [Explicit Connection Actions in Multiparty Session Types](https://www.doc.ic.ac.uk/~rhu/scribble/explicit.html).
  FASE 2017. The [extended draft](https://www.doc.ic.ac.uk/~rhu/scribble/fase17-long-draft.pdf#page=7)
  supplies Figure 2 for [scoped projection](Mpst/Connection/Core/Projection.lean),
  Figure 3 for [session steps](Mpst/Connection/Core/Semantics.lean) and §3.2 for
  [safety and progress](Mpst/Connection/Correspondence/Safety.lean). The
  [capacity certificate](Mpst/Connection/Analysis/Capacity.lean) uses an additional
  no-overflow premise. Our [alternative lifting theorem](Mpst/Connection/Analysis/Prompt.lean)
  permits unbounded backlogs under a ready-receiver condition.
  With the draft binder policy, the [five-role counterexample](Mpst/Connection/Analysis/Obstruction.lean)
  refutes unrestricted lifting from capacity one, even with
  [joint drainage](Mpst/Connection/Analysis/Stable.lean). Applying this finding to
  Theorem 1 depends on [how we read outer jumps in Figure 2 and sender
  silence in §3.2](Mpst/Connection/README.md#why-the-capacity-matters).

  We added [shared-path global execution](Mpst/Connection/Core/Global.lean) and
  an [exact criterion for two-way step correspondence](Mpst/Connection/Correspondence/Simulation.lean).
  The [general theorem](Mpst/Connection/Correspondence/Complete.lean) proves both directions
  at every capacity for every successful projection under the revised binder
  rule. It uses [role enabling](Mpst/Connection/Core/Role.lean), [open projections](Mpst/Connection/Correspondence/Residual.lean)
  and [causal FIFO histories](Mpst/Connection/Analysis/Causal.lean).
  [FIFO histories](Mpst/Connection/Correspondence/History.lean) distinguish data from
  handshakes even when they use the same label.
  Both directions [fail](Mpst/Connection/Examples/Failures.lean) with the draft binder
  policy. Our [revised binder rule](Mpst/Connection/Core/Binding.lean) preserves
  outer jumps and rejects that witness. The [classical CFSM comparison](Mpst/Comparison/Connection.lean)
  separately covers data events with all links initially connected.
- Fangyi Zhou. **Refining Multiparty Session Types.** PhD thesis, Imperial
  College London, February 2024. Chapter 3 supplies the definitions and
  proof targets for the [refined MPST formalisation](Mpst/Refinement/README.md).
  The [silent-prefix calculus](Mpst/Silent/README.md) removes dependent data
  and proves both directions of synchronous correspondence in that setting.
- Fangyi Zhou, Francisco Ferreira, Raymond Hu, Rumyana Neykova, and Nobuko Yoshida.
  [Statically Verified Refinements for Multiparty Protocols](https://arxiv.org/abs/2009.06541).
  OOPSLA 2020. Silent bindings, refinement predicates and recursion parameters.
- Kirstin Peters and Nobuko Yoshida.
  [Separation and Encodability in Mixed Choice Multiparty Sessions](https://arxiv.org/abs/2405.08104).
  LICS 2024. Synchronous choice fragments and encodability.
- Laura Bocchi, Raymond Hu, Adriana Laura Voinea, and Simon Thompson.
  [Mixed Choice in Asynchronous Multiparty Session Types](https://doi.org/10.1145/3798256).
  OOPSLA 2026. Distributed commitments and weak operational correspondence.
  [Full version](https://arxiv.org/abs/2602.23927).
- Franco Barbanera and Mariangiola Dezani-Ciancaglini.
  [Asynchronous Multiparty Sessions with Mixed Choice](https://arxiv.org/abs/2604.06872).
  2026. Direct session typing via coherence of communication label sets.

## Earlier foundations and alternatives

These papers motivate the [earlier comparisons](EXTENSIONS.md#earlier-comparisons).
The π-calculus work predates MPST.

- Atsushi Igarashi and Naoki Kobayashi.
  [A Generic Type System for the Pi-Calculus](https://www.fos.kuis.kyoto-u.ac.jp/~igarashi/papers/generic-pi.html).
  POPL 2001 and TCS 2004. A π-calculus precursor to parametric session safety.
- Lorenzo Bettini, Mario Coppo, Loris D’Antoni, Marco De Luca, Mariangiola Dezani-Ciancaglini, and Nobuko Yoshida.
  [Global Progress in Dynamically Interleaved Multiparty Sessions](https://mrg.cs.ox.ac.uk/publications/global-progress-in-dynamically-interleaved-multiparty-sessions/).
  CONCUR 2008. Interaction typing across sessions.
- Laura Bocchi, Kohei Honda, Emilio Tuosto, and Nobuko Yoshida.
  [A Theory of Design-by-Contract for Distributed Multiparty Interactions](https://mrg.cs.ox.ac.uk/publications/a-theory-of-design-by-contract-for-distributed-multiparty-interactions/).
  CONCUR 2010. Global assertions, history sensitivity and temporal satisfiability.
- Pierre-Malo Deniélou and Nobuko Yoshida.
  [Dynamic Multirole Session Types](https://mrg.cs.ox.ac.uk/publications/dynamic-multirole-session-types/).
  POPL 2011. Dynamic role membership and polling.
- Giuseppe Castagna, Mariangiola Dezani-Ciancaglini, and Luca Padovani.
  [On Global Types and Multi-Party Sessions](https://lmcs.episciences.org/773/pdf).
  LMCS 2012. Trace semantics allowing redundant behaviours to be omitted.
- Laura Bocchi, Weizhen Yang, and Nobuko Yoshida.
  [Timed Multiparty Session Types](https://kar.kent.ac.uk/43729/).
  CONCUR 2014. Time-error freedom and time progress.
- Julien Lange, Emilio Tuosto, and Nobuko Yoshida.
  [From Communicating Machines to Graphical Choreographies](https://mrg.cs.ox.ac.uk/publications/from-communicating-machines-to-graphical-choreographies/).
  POPL 2015. Synthesis of global graphs from a class of communicating machines.
- Marco Carbone, Sam Lindley, Fabrizio Montesi, Carsten Schürmann, and Philip Wadler.
  [Coherence Generalises Duality: A Logical Explanation of Multiparty Session Types](https://homepages.inf.ed.ac.uk/slindley/papers/arbiter.pdf).
  CONCUR 2016. Coherence proofs and arbiter processes.
- Rob van Glabbeek, Peter Höfner, and Ross Horne.
  [Assuming Just Enough Fairness to Make Session Types Complete for Lock-Freedom](https://arxiv.org/abs/2104.14226).
  LICS 2021. Justness, general merge and completeness for lock-freedom.
- Ilaria Castellani, Mariangiola Dezani-Ciancaglini, and Paola Giannini.
  [Global Types and Event Structure Semantics for Asynchronous Multiparty Sessions](https://arxiv.org/abs/2102.00865).
  Preprint 2021, revised 2024. See also their [synchronous account](https://arxiv.org/abs/2201.00221) (2022).
- Francesco Dagnino, Paola Giannini, and Mariangiola Dezani-Ciancaglini.
  [Deconfined Global Types for Asynchronous Sessions](https://arxiv.org/abs/2111.11984).
  LMCS 2023. Separates type inference from global well-formedness.

## Recent research comparisons

The [design questions](EXTENSIONS.md#research-comparisons-for-the-design)
are deferred. The 2027 entries refer to forthcoming conference papers.

- David Castro-Perez, Francisco Ferreira, and Sung-Shik Jongmans.
  [A Synthetic Reconstruction of Multiparty Session Types](https://sungshik.github.io/papers/popl2026.pdf).
  POPL 2026. Direct typing against global transition systems, mechanised in Agda.
- Omer Keskin, Nobuko Yoshida, and Rob van Glabbeek.
  [Formally Verified Liveness with Multiparty Session Types in Rocq](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2026.4).
  ITP 2026. Synchronous association and session liveness, especially Theorem 6.9.
- Jake Masters and Nobuko Yoshida.
  [Mixed Choice Multiparty Session Types, Precisely](https://arxiv.org/abs/2608.10704).
  [ESOP 2027](https://mrg.cs.ox.ac.uk/publications/mixed-choice-multiparty-session-types-precisely/).
  Scheduler processes and distinguishing contexts for synchronous subtyping.
- Dylan McDermott and Nobuko Yoshida.
  [Denotational Reasoning for Asynchronous Multiparty Session Types](https://arxiv.org/abs/2604.10646).
  ESOP 2026. Graded effects, adequacy and communication reordering.
- Aleksander Junge, Leo Seojun Lee, Joseph Paulus, Nobuko Yoshida, and David Parker.
  [Model Checking Probabilistic Multiparty Session Types](https://mrg.cs.ox.ac.uk/publications/model-checking-probabilistic-multiparty-session-types/).
  POPL 2027. Bottom-up verification via Markov decision processes under fair schedulers.

## Implementation reference

- **Scribble-Java tutorial.** The examples for Scribble 0.4 are a grammar reference for
  the parser and walkthroughs.
  [Tutorial](https://www.doc.ic.ac.uk/~rhu/scribble/tutorial/)
