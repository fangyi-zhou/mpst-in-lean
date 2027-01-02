# Silent projection without refinements

Import `Mpst.Silent`. The [correspondence theorem](Correspondence.lean)
proves that a global protocol and any network of its silent projections are
**strongly bisimilar for visible rendezvous**. This is a synchronous calculus
based on Chapter 3 of Fangyi Zhou’s *Refining Multiparty Session Types*.
It retains ordinary payload signatures and removes dependent bindings and
knowledge contexts. The [refined development](../Refinement/README.md) adds both and proves
two-way correspondence under a revised association relation.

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

## Reading the rules

The notation follows Chapter 3, especially Definition 3.18 (p. 42),
Figure 3.5 (p. 48) and Figure 3.6 (p. 52). We omit value binders, predicates
and context updates. $S$ is an ordinary payload signature. The thesis
reserves $\Phi$ for the type-variable context, $\Gamma$ and $\Sigma$ for
global and local typing contexts, and $\varepsilon$ for the empty trace.

| At role $p$ | Meaning | [Lean](Local.lean) |
| --- | --- | --- |
| $q\oplus\{\ell_i(S_i).L_i\}_{i\in I}$ | Choose an output to $q$ | `Guard.act .send q` |
| $q\mathbin{\&}\{\ell_i(S_i).L_i\}_{i\in I}$ | Offer inputs from $q$ | `Guard.act .receive q` |
| $\sum\{\ell_i(S_i).L_i\}_{i\in I}$ | Retain alternatives of a communication elsewhere | `Guard.sum` |
| $L\rightsquigarrow L'$ | Traverse one silent alternative after exposing the head | `L ⇝ L'`, scoped to `Mpst.Silent` |

### Projection and the red/blue example

For $G=p\to q\{\ell_i(S_i).G_i\}_{i\in I}$, write $L_i$ for the projection
of $G_i$ onto the role at hand. The sender gets $q\oplus$, the receiver
gets $p\mathbin{\&}$ and an absent role gets $\mathbf{end}$. A participating
bystander gets the silent sum of the projected branches. Each branch must
expose an action. Across distinct branches all such actions must be inputs
from the same peer with disjoint labels. A singleton sum has no pair to
compare and can therefore precede an output.

Here are the terms from [Choice.lean](../../examples/Silent/Choice.lean),
with empty payload signatures suppressed.

```text
G   = A → B { left . B → C : red . end, right . B → C : blue . end }
L_A = B ⊕ { left . end, right . end }
L_B = A & { left . C ⊕ red . end, right . C ⊕ blue . end }
L_C = ∑ { left . B & red . end, right . B & blue . end }
```

### Global steps

[Global.lean](Global.lean) implements the following rules with leading
recursion binders exposed by finite unfolding.

$$
\frac{j\in I}
{p\to q\{\ell_i(S_i).G_i\}_{i\in I}
 \xrightarrow{p\to q:\ell_j(S_j)} G_j}
\quad\text{[G-Pfx]}
$$

$$
\frac{G\xrightarrow{\alpha}G' \qquad
 \{p,q\}\cap\mathrm{subj}(\alpha)=\varnothing}
{p\to q:\ell(S).G\xrightarrow{\alpha}p\to q:\ell(S).G'}
\quad\text{[G-Cnt]}
$$

The second rule crosses a singleton prefix. For a recursive head,
[G-Rec] uses a step of $G[\mu t.G/t]$ to derive the same step from
$\mu t.G$. In Lean, `Head` incorporates this unfolding before either rule.

### Local steps and rendezvous

At role $p$, the visible rules use the full communication label. The
direction of the arrow between roles identifies the sender.

$$
\frac{j\in I}{q\oplus\{\ell_i(S_i).L_i\}_{i\in I}
 \xrightarrow{p\to q:\ell_j(S_j)}L_j}
\quad\text{[L-Send]}
$$

$$
\frac{j\in I}{q\mathbin{\&}\{\ell_i(S_i).L_i\}_{i\in I}
 \xrightarrow{q\to p:\ell_j(S_j)}L_j}
\quad\text{[L-Recv]}
$$

$$
\frac{j\in I}{\sum\{\ell_i(S_i).L_i\}_{i\in I}\rightsquigarrow L_j}
\quad\text{[L-Pre-Sil]}
\qquad
\frac{L\rightsquigarrow L''\qquad L''\xrightarrow{\alpha}L'}
{L\xrightarrow{\alpha}L'}
\quad\text{[L-Pre]}
$$

Figure 3.6 also gives two silent recursion rules for known and irrelevant
parameters. Without parameters, `Term.Exposes` handles unfolding before
a sum or an action. Thus `SilentStep` counts sum selections only.
`Visible.pre` permits finitely many such selections before a visible
action. There is no trailing silent reduction.

For $\alpha=p\to q:\ell(S)$, the configuration rule is

$$
\frac{\mathscr S(p)\xrightarrow{\alpha}L_p'
 \qquad \mathscr S(q)\xrightarrow{\alpha}L_q'}
{\mathscr S\xrightarrow{\alpha}
 \mathscr S[p\mapsto L_p',q\mapsto L_q']}.
$$

Only the two participants change. After A selects left, B must send red
and C still has $L_C$. When B sends red, C derives

$$
L_C\rightsquigarrow B\mathbin{\&}\mathsf{red}.\mathbf{end}
 \xrightarrow{B\to C:\mathsf{red}}\mathbf{end}.
$$

By [L-Pre], C can take that visible action directly from $L_C$. C never
receives left. Scheduling the silent step independently would let C
commit to blue and leave the network stuck, as `eager_stuck` proves.

## Why association replaces equality

After left, fresh projection onto C offers only red. The actual C still
offers red and blue. Write $\mathscr S\Leftrightarrow G$ for the Lean
association, borrowing the thesis symbol but changing its definition.
At the next participation, required labels must be available and every
matching successor must be related. The actual endpoint can offer extra
inputs from the same peer. Its outputs must agree exactly. Hence C can
retain blue, while B cannot send it.

## How the proof works

1. [Global reduction](Global.lean) exposes leading recursion binders and
   permits a disjoint action beneath a singleton prefix. `Occurs` witnesses
   participation at finite depth in the unfolded protocol.
2. [Projection](Projection.lean) is a relation on closed, intrinsically
   scoped terms. Sender and receiver menus agree by label and payload.
   An absent role projects to end. Other bystanders retain a silent sum.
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
   Idle roles stay related even when their endpoint still contains an earlier silent sum.
5. For reverse matching, `enabled` inducts on the sender’s finite frontier.
   A sender at the head determines the global branch. Otherwise a visible
   output forces the skipped prefix to be singleton. `Front.receiver`
   excludes a receiver blocked at that prefix by a send or by an input from
   another peer. Thus the action commutes. `Associated.after` relates the
   actual successors without postulating local determinism.

   More explicitly, suppose the sender p skips a prefix from a to b.
   The intended receiver q cannot be a, who must send. It cannot be b
   either, since b must receive from a and p differs from a. Both subjects
   are therefore disjoint from the prefix. Apply the induction hypothesis
   in its continuation and rebuild the prefix with [G-Cnt].

6. [Classical comparison](Classical.lean) proves `Associated.classical_iff`.
   The [classical rule](../Scoped/Syntax/Reduction.lean) allows commuting across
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
Progress requires a separate guardedness argument. In the refined calculus
even a singleton silent prefix can extend the local typing context. See
[erasure and full merge](../Refinement/README.md#chapter-2-erasure-and-the-repaired-projection)
and [convergence and association](../Refinement/README.md#convergence-and-association)
for the corresponding results with symbolic bindings.
