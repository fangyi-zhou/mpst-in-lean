# Silent projection without refinements

**Research plan.** Can we retain a bystander's alternatives locally, without
merging them at projection time, and still obtain two-way operational
correspondence? Start with the synchronous calculus of Chapter 3 of Fangyi
Zhou's *Refining Multiparty Session Types* stripped of data dependencies.
The results below are proof targets. The reverse direction is open in the
thesis. A proof here would still need lifting to dependent contexts.

## The smallest useful example

```text
A → B { left  : B → C : red . end,
        right : B → C : blue . end }

C projects to Φ { left : B?red.end, right : B?blue.end }
```

C never observes left or right. Its first observable actions are receiving
red or blue from B. After left, B can only send red. C is unchanged and
still offers both inputs. The fresh projection of the residual global onto
C offers only red. Thus equality with reprojection is already too strong
without a single data variable.

A silent path is evidence for a visible step. **Do not schedule a local τ
as an independent network move.** Otherwise C could commit to blue before
A selects left, leaving B and C stuck. Prove this negative example for a
separately defined eager semantics. Compare the two systems at the point of
commitment, including their enabled actions.

## Minimal calculus

- Reuse [scoped terms](../Scoped.lean), roles `Fin n`, distinct labels,
  nonempty directed choices and [communications](../Communication.lean).
  Keep ordinary payload sorts as inert signatures. No expressions, binders
  for values, multiplicities, knowledge sets or solver. First restrict to
  closed recursion-free terms. Use a local guard with send, receive and Φ
  cases so existing scoped substitution remains available.
- Project the participants normally. For a bystander absent everywhere
  return end. For one present in every continuation retain a Φ indexed by
  the original alternatives, including singleton families. Reject mixed
  presence. Require distinct continuations by branch index to be pairwise
  compatible as in `rmpst/projection.tex`. Peel Φ on either side universally
  until reaching inputs from the same peer with disjoint label sets.
  In particular identical sends across alternatives are excluded.
- Define the thesis global step with independent commutation only under a
  singleton prefix. The [existing global step](../Scoped/Reduction.lean)
  permits the same action in every alternative. Prove inclusion first.
  Investigate equality on projectable terms via the prohibition on common
  bystander outputs. Do not assume the relations coincide.
- Define raw τ by selecting a Φ continuation, later also unfolding μ.
  At role r, `Visible r L a L'` means a finite τ prefix followed by a
  matching send or receive at r. No trailing τ. A configuration step
  synchronises the two subjects on the same communication, keeping every
  other entry unchanged. Use total configurations with end for absent
  roles initially. Relate this convention to the thesis's partial maps.

## Proposed proof for finite protocols

Use an asymmetric relation `Covers actual projected`. The actual endpoint
may still be waiting to learn a past choice. The two directions of matching
have different jobs.

1. **Local inversion.** Prove that a compatible family exposes only inputs
   when it has multiple alternatives, and no two alternatives expose the
   same input. Prove determinacy per visible action. A singleton Φ can
   expose a send. Include nested singleton prefixes in both tests.
2. **Coverage.** On finite terms compare the visible heads after looking
   through Φ. Require equal output offers, or input inclusion from projected
   to actual with the same peer. Require matching continuations to be
   covered for every projected action, and match termination explicitly.
   Prove reflexivity, transitivity, singleton transparency and coverage of
   each member by a compatible Φ. No merge function is needed.
3. **Projection lemmas.** For a global step prove both subjects' projections
   take that action to the corresponding residual projections, up to
   coverage. Every unchanged bystander projection covers its residual.
   In the singleton commuting case, rebuild the prefix and check explicitly
   when a subject's last occurrence disappears. Prove projectability of
   the residual alongside these lemmas.
4. **Forward.** Relate a configuration to a global by pointwise coverage
   of its projections. Match both projected moves by actual moves and use
   transitivity at idle roles. Establish association initially.
5. **Reverse, the key experiment.** An actual rendezvous gives a projected
   send by output equality. Input inclusion alone cannot give a projected
   receive. Prove a global enabling lemma by induction on the global.
   If the sender is the head sender, the send selects the branch. If it is
   the head receiver, it cannot send. Otherwise its output forces a
   singleton prefix. If the intended receiver participates in that prefix,
   its actual head must also permit this rendezvous. A head sender cannot
   receive, and a head receiver expects the head sender, a different peer.
   Thus both subjects are disjoint from the prefix. Descend past the
   singleton and commute back out. Derive the projected receive from the
   resulting global step, then use local determinacy to identify the
   actual successors with those from the forward proof.

The target is a **strong bisimulation of the visible global and configuration
LTSs** for projectable globals. Local τ is internal to the premises of a
rendezvous. This says nothing about strong bisimulation of the raw local τ
systems. If coverage fails, retain the smallest witness and distinguish
arbitrary covered states from states reachable together from projection.

## Independent checks and extensions

- Compare Φ with ordinary external-choice merge on the common fragment.
  Flatten compatible input families and prove both directions of visible
  step matching, including successors. This is a check on the semantics,
  independent of the direct correspondence proof.
- Reconstruct the thesis's convergence relation without contexts. Test
  whether convergence implies coverage on well-formed endpoints. The
  shared unique visible trace and the asymmetric silent suffixes must be
  accounted for. Keep this separate from the direct proof so we can tell
  which machinery refinements actually require.
- Add guarded recursion with scoped unfolding. Replace finite head
  comparison by a simulation closed under successor pairs. Check productive
  exposure, silent-only cycles, outer jumps and projection under substitution.
  Test μt. A → B : Foo . C → D : Bar . t with either pair arbitrarily far
  ahead. Do not use a finite unfolding bound as a proof of correspondence.
- Return to [refinements](../Refinement/README.md) by decorating silent
  branches with bindings. Recheck singleton transparency first. Crossing
  one Φ now changes the context. The sender argument concerns control
  flow only and cannot by itself establish agreement of dependent actions.

## First Lean milestone

Under `Mpst.Silent`, define Φ, compatibility, τ and visible actions. Derive
both inputs for C, prove uniqueness of the selected alternative, and check
the eager deadlock above. Then add finite projection and prove the enabling
lemma before investing in recursion or a general merge comparison.
Keep the original chapter's rules and any changes separately named.
