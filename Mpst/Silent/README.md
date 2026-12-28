# Silent projection without refinements

Import `Mpst.Silent`. The [correspondence theorem](Correspondence.lean)
proves that a global protocol and any network of its silent projections are
**strongly bisimilar for visible rendezvous**. This is a synchronous calculus
based on Chapter 3 of Fangyi Zhou’s *Refining Multiparty Session Types*.
It retains ordinary payload signatures and removes dependent bindings and
knowledge contexts. The theorem does not settle the refined converse.

## Result

```lean
theorem operational_correspondence (t : ∀ r, Projects r g (m r)) :
    ∃ B, Bisimulation B ∧ B g m
```

The witness is `Associated`. For every related pair, `Associated.forward`
matches every global step with a network step and `Associated.reverse`
matches every network step with a global step. Both preserve the same
communication and association of the residuals. The corresponding
`forward_run` and `reverse_run` lemmas cover arbitrary finite traces.
There is no merge premise, recursion bound or assumption of matching steps.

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

[Choice.lean](../../examples/Silent/Choice.lean) proves that these endpoints
project, that C can initially accept either input and that after left the
red rendezvous succeeds. If C independently resolves Φ to blue, the resulting
network admits no rendezvous (`eager_stuck`). The actual [local semantics](Local.lean)
uses a finite silent prefix as evidence for a visible move. A network step
changes only the sender and receiver. There is no separately scheduled τ.

## How the proof works

1. [Global reduction](Global.lean) exposes leading recursion binders and
   permits a disjoint action beneath a singleton prefix. `Occurs` witnesses
   participation at finite depth in the unfolded protocol.
2. [Projection](Projection.lean) is a relation on closed, intrinsically
   scoped terms. Sender and receiver menus agree by label and payload.
   An absent role projects to end. Other bystanders retain a Φ family.
   Each member exposes a real action. Distinct members can only receive
   disjoint labels from the same peer. `Family.covers` proves that selecting
   one member loses no moves of that member and retains its continuations.
3. [Association](Association.lean) permits extra inputs from the same peer
   and requires exact outputs. `Projects.related` establishes it from
   projection. The inductive `Front` traverses finitely many skipped
   prefixes before a role acts or is absent. The greatest fixed point
   `Related` is taken across actions, so recursive continuations need no
   unfolding budget. An infinite silent justification for a send is excluded.
4. [Forward matching](Correspondence.lean) uses `Step.effect` at each role.
   It proves readiness and preservation for every matching successor.
   Idle roles stay related even when their endpoint still contains an old Φ.
5. For reverse matching, `enabled` inducts on the sender’s finite frontier.
   A sender at the head determines the global branch. Otherwise a visible
   output forces the skipped prefix to be singleton. `Front.receiver`
   excludes a receiver blocked at that prefix by a send or by an input from
   another peer. Thus the action commutes. `Associated.after` relates the
   actual successors without postulating local determinism.
6. [Classical comparison](Classical.lean) proves `Associated.classical_iff`.
   The [classical rule](../Scoped/Reduction.lean) allows commuting across
   every alternative. Such a step would require a bystander output even
   in the first alternative, which forces a singleton. Thus both global
   relations agree on associated states, including reachable residuals.

[Independent.lean](../../examples/Silent/Independent.lean) constructs a
recursive projection of μt. A → B : Foo . C → D : Bar . t and proves that
either pair can advance arbitrarily far without the other.

```sh
lake build
lake env lean examples/Silent/Choice.lean
lake env lean examples/Silent/Independent.lean
```

## Scope

Projection is relational. This development does not provide an executable
projector or claim that every closed protocol projects. It uses finite
exposure of recursive heads and checks compatibility through visible offers.
It proves correspondence, not progress for unguarded terms. Comparison with
local merge and the thesis’s convergence relation remain separate questions.
The [refinement plan](../Refinement/README.md) must revisit singleton
transparency since a silent prefix can then change the typing context.
