# A pending send and ECOOP 2023 Figure 7

The [Lean witness](Async/Pending.lean) concerns the all-branches premise in
GR-Ctx-ii of the [published paper](https://mrg.cs.ox.ac.uk/publications/designing-asynchronous-multiparty-protocols-with-crash-stop-failures/main.pdf#page=12).
The [extended version](https://arxiv.org/pdf/2305.06238#page=12) also prints
that premise. This is an obstruction to the configuration-to-global direction
of Theorem 11 under that reading.

Let A be unreliable and B reliable. All messages have empty payloads.
The code uses `false` for Ping and `true` for Pong.

```text
A → B {
  Ping. A → B { Pong.end, crash.end },
  crash.end
}
```

1. A projects to `B!Ping.B!Pong.end`. B can detect failure at either input.
   The theorem `initial_projection` computes both roles with the executable
   projector. Theorems `first` and `reachable` establish the first send in
   the two semantics.
2. Ping is in flight. The sender projects to the selected continuation and
   the receiver retains the outer menu. The only nonempty queue contains Ping.
   Theorem `exact_middle` checks the runtime projection and all-branch queue
   association, including the unselected recovery continuation after removing
   the queue head. No strict subtyping is needed.
3. The configuration admits the Pong output immediately. In the global type,
   only GR-Ctx-ii could lift it through the pending Ping. A is distinct from B,
   but the outer recovery continuation is end and cannot emit Pong.
   Theorem `counterexample` pairs the enabled output and association with the
   absence of a matching global successor.

### Where the proof needs a different argument

In the [extended proof of Theorem 11, output case, page 54](https://arxiv.org/pdf/2305.06238#page=54),
the pending case refers back to the ready case. At a ready prefix an independent
actor is outside both participants and has a merge over all continuations.
At a pending prefix the sender can itself be that actor. Definition 3 gives
it only the selected continuation. A move of this projection gives no move of
the discarded recovery continuation. The witness has no failed roles or
dagger annotations, so the consistency conditions in Appendix B.1 are trivial.
The issue already appears without a crash taking place.

The alternative `PendingRule.selectedOnly` advances just the chosen continuation.
Theorem `selected_send` checks this step. This alone does **not** repair the
general correspondence proof. Definition 10 A4 also quantifies over every
continuation after popping Ping. The unselected end would then have to account
for a nonempty Pong queue. Theorem `queues_block_repair` proves the resulting A4 contradiction. A repair
must revisit queue association too.
The stream model tracks only the selected future, so its existing theorem
does not establish the printed rule.

The formal result is about the Lean transcription. It does not decide the
authors' intent or establish that every later formulation shares the issue.

## Candidate change

[Selected.lean](Async/Selected.lean) keeps all-branch checking at ready choices.
At a pending choice it follows only the selected continuation after removing the
data head, or after observing the empty queue for detection. `Exact.selected`
shows that this admits every previously exact association. `Pending.matched`
checks both endpoints and queues before and after Pong, with matching global
and local steps. This establishes the repair for this example only.
