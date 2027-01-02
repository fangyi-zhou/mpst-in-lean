# A nonregular witness for asynchronous subtyping failure

Two guarded recursive local types can fail asynchronous subtyping even when
every finite-state output policy has a matching execution of the expected
type. This example gives a counterexample to the regular-representative
claim in Theorem C.13 of Ghilezan, Pantović, Prokić, Scalas, and Yoshida.
The witness is a Thue–Morse bit stream.
[Journal article, Appendix C.2](https://backend.orbit.dtu.dk/ws/portalfiles/portal/345994362/3565026.pdf#page=66)

## The two endpoints

Let `q`, `r`, and `s` be distinct peers of the endpoint under comparison.
All messages carry the same payload sort, which we omit. The symbol `⊕`
denotes an output choice, and `0`, `1`, and `d` are message labels.

The producer chooses a bit, sends a copy to each of `q` and `r`, sends
`d` to `s`, and repeats.

```text
P = μX. ⊕ { q!0. r!0. s!d. X,
            q!1. r!1. s!d. X }
```

The expected type starts in `S`. Each checking round sends a bit `b` to
`q`, then two bits to `r`. It stays in checking mode when those two bits
are `b` and `1−b`, in that order. At the first mismatch it switches
permanently to `F`, which sends to all three peers in each round.

```text
S = μX. ⊕ { q!0. E₀(X), q!1. E₁(X) }

E_b(X) = ⊕ { r!b. O_b(X), r!(1−b). F }
O_b(X) = ⊕ { r!(1−b). X, r!b. F }

F = μY. ⊕ { q!0. R(Y), q!1. R(Y) }
R(Y) = ⊕ { r!0. s!d. Y, r!1. s!d. Y }
```

Here `E₀`, `E₁`, `O₀`, `O₁`, and `R` are abbreviations for finite
pieces of syntax. The expressions `b` and `1−b` stand for literal labels
after expanding those abbreviations.

## Which producer streams refute subtyping?

Resolving the producer's output choices fixes a word `w`. Both its
`q` and `r` projections are `w`, and its `s` projection is
`d d d …`. Since both types only send, the chosen producer path is
the entire single-output pruning, and the expected endpoint has a unique
single-input pruning that retains all its output choices.

On these paths, the paper's rules `[ref-out]` and `[ref-B]` match each
send against the first unmatched send to the same peer, with the same
label. Consequently, a match must preserve each channel's label
sequence. Conversely, when both paths have the same label sequence on
each of these three channels and every channel occurs infinitely often,
one can repeatedly match the next producer send. Its counterpart is at
a finite position on the expected path and can overtake the intervening
sends to other peers. After every match both residual action sets still
contain all three sends, as `[ref-B]` requires.
[Journal article, Definitions 3.2, 3.3, and 3.13](https://doi.org/10.1145/3568422) ·
[Lean channel-order lemmas](../../Mpst/Scoped/Async/Subtyping/ChannelOrder.lean)

The required `q` and `r` projections determine a unique path of `S`.
At round `i`, counting from zero, it must choose `w(i)` on `q`
and `w(2i)`, `w(2i+1)` on `r`, as long as it stays in checking mode.

- If `w(2i) = w(i)` and `w(2i+1) = 1−w(i)` for every `i`, the
  expected path stays in checking mode forever. The producer's first
  send to `s` has no counterpart, so the producer pruning refutes
  subtyping.
- If either equality fails at any index, the expected path enters `F`.
  From then on it sends to all three peers, continuing the `q` and
  `r` projections from their current positions in `w`. Its
  `s` projection is `d d d …`, so the two paths refine.

The Thue–Morse word `01101001…` satisfies the two equalities and gives
a refutation. See `stream_refutes_iff` in the Lean example.
[Lean proof](NonregularOutput.lean)

## Why every regular output pruning has a match

A regular single-output pruning of `P` has finitely many states and
exactly one successor at each reachable state. Its unique infinite
action path is eventually periodic. Taking the first send and then
every third action yields an eventually periodic producer word.

Any word satisfying the two equalities above has no positive eventual
period. Suppose there is one and take the smallest positive period.
If it is even, say `2k`, applying it at sufficiently
large even positions and using `w(2i) = w(i)` yields the smaller
positive period `k`. If it is odd, say `2k+1`, applying it at
sufficiently large even and odd positions gives
`w(i+k) = 1−w(i)` and `w(i+k+1) = 1−w(i)`. The tail would then be
constant, which contradicts `w(2i+1) = 1−w(2i)`.
Thus no regular pruning produces a word that passes all the checks.
[Lean proof](NonregularOutput.lean)

## Effect on the completeness argument

Theorem C.13 asserts that a refuting SO/SI pair can be replaced by a
regular refuting pair. In this example there is a refuting SO tree, the
SI tree is fixed, and every regular SO tree has a match. Every finite
prefix of the Thue–Morse producer word also has an eventually constant
completion, which illustrates why preserving a chosen finite prefix
cannot guarantee that the pruning still refutes. This defeats the
regular-witness step in the published operational-completeness proof.
Whether the operational-completeness theorem has another proof is a
separate question.
[Journal article, §5](https://doi.org/10.1145/3568422) ·
[Appendix C.2](https://backend.orbit.dtu.dk/ws/portalfiles/portal/345994362/3565026.pdf#page=66)

Ekici and Yoshida reformulate the negation of SISO refinement. Their Coq
theorem `lcompletenessI` equates the negation of subtyping with the
explicit refutation predicate `nsubltypeI`. Its witnesses range over
coinductive SO and SI trees, so the Thue–Morse tree fits that theorem.
[ITP 2024 paper](https://doi.org/10.4230/LIPIcs.ITP.2024.13) ·
[Coq theorem](https://github.com/ekiciburak/async-mpst-st/blob/66d52113bde90b4493b4ed3535d9c3f1e436968d/completeness/completeness.v#L18-L25) ·
[Coq witness definition](https://github.com/ekiciburak/async-mpst-st/blob/66d52113bde90b4493b4ed3535d9c3f1e436968d/negations/nsubtyping.v#L12-L17)

The `acm` branch is the expanded 2026 Coq artifact. Definition 4.5 and
Corollary 5.2 of its companion article give the same witness scope and
equivalence. The article leaves liveness preservation under subtyping
and process subject reduction to future work.
[Expanded Coq paper, §§4–5 and 7](https://mrg.cs.ox.ac.uk/publications/formalising-asynhronous-session-subtyping/main.pdf) ·
[Archived Coq artifact](https://doi.org/10.5281/zenodo.18268293)

### The later top-down result

Definition 5 in Pischke, Masters, and Yoshida's 2026 journal article
uses the same quantifier order as Definition 3.7 in POPL 2021 and
Definition 3.13 in the 2023 TOCL article. For each single-output pruning
of the subtype and each single-input pruning of the supertype, some pair
of SISO paths must refine. The SISO rules retain output payload covariance,
input payload contravariance, the allowed anticipation prefixes, and the
residual action-set equality. The send-only, fixed-payload example above
therefore also applies to their local subtyping relation.
[POPL 2021, §3](https://mrg.cs.ox.ac.uk/publications/precise-subtyping-for-asynchronous-multiparty-sessions/main.pdf#page=8) ·
[2023 TOCL article, §3](https://doi.org/10.1145/3568422) ·
[2026 journal article, §2.3](https://arxiv.org/html/2505.17676v4#S2.SS3)

The 2023 TOCL revision changed what the bottom-up theory guarantees. It
uses fair session liveness as the criterion for operational preciseness,
replacing the POPL paper's absence of reachable errors, and restricts
recursive process typing to repair an unsound interaction with subtyping.
The 2026 paper builds on that revised bottom-up theory.
[2023 TOCL article, §§2.3 and 7](https://doi.org/10.1145/3568422) ·
[2026 journal article, §6](https://arxiv.org/html/2505.17676v4#S6)

Relative to the 2025 top-down extended abstract, the 2026 journal
article reports corrections to the global transition semantics,
full revised proofs, and new examples.
[2025 extended abstract](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely/main.pdf) ·
[2026 journal manuscript, §1.3](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely-journal/main.pdf#page=5)

Relative to the original subtyping papers, the journal adds a global
runtime semantics with in-flight messages and anticipated actions, and
a coinductive full-merge projection that yields both an endpoint and
its outgoing queue. Definition 21 uses
subtyping to associate those projections with an optimised typing context.
Theorem 11 asks for each context step to have a matching global step that
preserves association. Theorem 12 asks for a step on each side when the
global type can step, allowing a different global step from the one in
the premise. The resulting pair must also be associated. Theorem 13
derives liveness from projection liveness and
reuses Ghilezan et al.'s downward closure of liveness under subtyping
(Lemma 24 in the 2026 paper, citing Lemma 4.10 of the 2023 paper). These
results start with positive subtype judgments. Theorem C.13 asserts
the existence of regular witnesses for negative judgments.
[2026 journal article, §§2–5](https://arxiv.org/html/2505.17676v4#S2) ·
[Oxford Research Archive copy](https://ora.ox.ac.uk/objects/uuid:054383ff-2367-4e76-b147-dca84b8abc51/files/r8k71nk79z)

There is a separate proof obligation in that reuse. The 2023
Lemma 4.10 assumes structurally congruent queues. Congruence can commute
messages to different recipients, but preserves their payload sorts. The
2026 journal compares projected queues covariantly in their payloads
and invokes Lemma 24 at that wider relation in Theorem 13. Applying
the 2023 result here needs a further argument for queues related by
proper payload subsorting. Lean proves that a safe live reference remains
fair-live under pointwise asynchronous endpoint subtyping and covariant
queue payloads, including contexts with omitted roles. This transfer is
used to establish safety, deadlock freedom, and fair liveness for
validated contexts associated with balanced global types.
[2023 TOCL article, §4.2](https://backend.orbit.dtu.dk/ws/portalfiles/portal/345994362/3565026.pdf#page=25) ·
[2026 manuscript, queue subtyping](https://arxiv.org/html/2505.17676v4#S2.SS4) ·
[2026 manuscript, liveness transfer](https://arxiv.org/html/2505.17676v4#S5.SS3) ·
[Lean queue liveness transfer](../../Mpst/Scoped/Async/Association/Liveness/Queues.lean) ·
[Lean variance-aware endpoint replacement](../../Mpst/Scoped/Async/Association/Variance/Partial.lean) ·
[Lean associated-context properties](../../Mpst/Scoped/Async/Association/Liveness/Observed.lean)

The repository checks two separate failures of the printed Theorem 11.
Definition 21 permits extra context roles that can step independently
of the global type. Even with exactly the global roles, a single subtype
payload can match different declared sorts in different branches, while
the global context rule requires one identical action across them.
The Lean development addresses these cases with `IdleOutside` and
`SubsortedStep`. The resulting completeness theorem matches each
context send or receive with a global step and reestablishes
association, including subtyping of the sender's residual endpoint
after an anticipated send.
[Extra context roles](../AsyncAssociation/ExtraContextRole.md) ·
[Branch-dependent payloads](../AsyncAssociation/PayloadBranching.md) ·
[Lean completeness theorem](../../Mpst/Scoped/Async/Association/Completeness.lean)

## Checking the Lean development

`exists_scoped_refutation_requiring_nonregular_output` states the
counterexample for guarded, label-deterministic scoped endpoints.
`output_cuts_do_not_certify_refutation` also rules out every finite
output cut with suffix action-set restrictions for this pair.
The paper's rules are instantiated directly in the argument above.
Lean checks the corresponding results against this repository's
definitions. [Lean source](NonregularOutput.lean)

```sh
lake build
lake env lean examples/AsyncPreciseness/NonregularOutput.lean
```
