# Output inversion depends on the selected label

Consider the following local types. Each branch ends after its second send,
and (p) and (q) are distinct peers.

```text
S = p!{ a . q!x . end, b . q!y . end }
T = q!{ x . p!a . end, y . p!b . end }
```

The precise asynchronous subtyping judgment (S leq_a T) holds. An
output pruning of (S) selects either (a) or (b). The corresponding
path of (T) selects (x) or (y) respectively, and the two sends can
be reordered because they have different recipients. Neither type has
inputs, so input pruning preserves every send choice.

There is no reachable send menu in (T) offering both (a) and (b).
Consequently the output inversion in Lemma 16(1) cannot give a context
with a nonempty set of retained holes that each offer all the initial
labels of (S). An empty retained set would give no matching send.
For a step that chooses (a), the matching context retains (x).
For a step that chooses (b), it retains (y).
[Journal manuscript, §5.1](https://arxiv.org/html/2505.17676v4#S5.SS1)

Lean checks the subtyping judgment on scoped local types and proves
the absence of a common send menu at every reachable residual. It also
proves an inversion result for a selected output against any
single-input pruning of the reference, including the legal finite
prefix and the SISO continuation comparison.
[Checked example](OutputInversion.lean) ·
[Inversion theorem](../../Mpst/Scoped/AsyncAssociationInversion.lean)
