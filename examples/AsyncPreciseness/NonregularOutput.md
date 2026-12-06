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
[Lean channel-order lemmas](../../Mpst/Scoped/AsyncChannelOrder.lean)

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

Ekici and Yoshida's Coq theorem `lcompletenessI` equates the negation of
subtyping with the explicit refutation predicate `nsubltypeI`. Its
witnesses range over coinductive SO and SI trees, so the Thue–Morse tree
fits that theorem.
[Coq theorem](https://github.com/ekiciburak/async-mpst-st/blob/66d52113bde90b4493b4ed3535d9c3f1e436968d/completeness/completeness.v#L18-L25) ·
[Coq witness definition](https://github.com/ekiciburak/async-mpst-st/blob/66d52113bde90b4493b4ed3535d9c3f1e436968d/negations/nsubtyping.v#L12-L17)

### The later top-down result

Pischke, Masters, and Yoshida retain the SO/SI quantifiers and the SISO
send rules in their 2026 journal article (§2.3, Definition 5). The
send-only, fixed-payload example above therefore also applies to their
local subtyping relation.
[Journal manuscript, §2.3](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely-journal/main.pdf#page=10)

Their completeness theorem concerns transition correspondence. Given an
already associated global protocol and local typing context, a context
step has a corresponding global step that preserves association. The
proofs use the existing liveness preservation result for subtyping.
The regular-representative claim of Theorem C.13 concerns the existence
of witnesses for failed subtyping, which is outside this correspondence.
[Journal manuscript, Definition 21 and Theorems 11–13](https://mrg.cs.ox.ac.uk/publications/asynchronous-global-protocols-precisely-journal/main.pdf#page=25)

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
