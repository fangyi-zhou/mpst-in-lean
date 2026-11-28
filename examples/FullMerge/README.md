# Full-merge trace checks

[OutputPruning.lean](OutputPruning.lean) checks a finite protocol where C may
send `y` to D before A selects an outer branch. Each branch offers that send.
A projection that keeps only `x` at C loses the legal one-event prefix. The
executable regression exercises rejection of the same protocol.

[HiddenCycle.lean](HiddenCycle.lean) compares finite-head projection with
unrestricted coinductive projection on this recursive protocol.

```text
μt. A → B {
  again: t,
  leave: C → D: notice. end
}
```

The coinductive certificate assigns C the endpoint `D!notice.end` and D the
endpoint `C?notice.end`. A and B have the corresponding recursive choice
and end after `leave`. At C and D the hidden choice has identical projected
operands, so the same certificate works for full coinductive merge by
idempotence. [Masters and Yoshida, Definitions 4.5 and 4.7](https://arxiv.org/html/2610.28525v1#S4.SS1)

Lean checks that these endpoints admit `C!D:notice` from empty queues.
A finite derivation of the corresponding initial global step would need
a smaller derivation in the `again` branch, which returns to the same
protocol. The executable full projector rejects C because its first
visible head cannot be exposed by a finite derivation.

The example separates the executable projector from the unrestricted
coinductive rules. The protocol falls outside the paper's weak-balanced
restriction. [Masters and Yoshida, Example 3.19 and Theorem 4.10](https://arxiv.org/html/2610.28525v1#S3.SS4)

```sh
lake env lean examples/FullMerge/OutputPruning.lean
lake env lean examples/FullMerge/HiddenCycle.lean
```
