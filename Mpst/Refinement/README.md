# Refined MPST in Lean

[Silent projection without refinements](../Silent/README.md) now has a two-way correspondence proof.
The stages below concern the subsequent extension with data and contexts.
Reuse the control-flow proof only where its lemmas survive context updates.

**Plan only.** Use Fangyi Zhou, *Refining Multiparty Session Types*, Chapter 3,
“A Theory of Refined Multiparty Session Types”. Source references below are
relative to the thesis checkout at revision `f22bd83`, under `rmpst/`.
Chapter 2 supplies the target of erasure. The OOPSLA 2020 paper is background.
Keep the theory in `Mpst.Refinement` and its bridge to classical MPST in
`Mpst.Comparison.Refinement`. No changes to the classical calculus are required
to start.

The primary target is **forward simulation with the same symbolic action**.
Write `g` for a global context and type, and `s` for a configuration of local
contexts and types. The statement in `relating.tex` is

```text
Associated s g → GlobalStep g a g' →
  ∃ s', ConfigStep s a s' ∧ Associated s' g'
```

Try the stated hypotheses first. Record any extra premises separately and
show how initial projection establishes them and how steps preserve them.
The converse is explicitly conjectural. Erasure is a separate theorem.

## First experiment

Use the example in `semantics/example-abab.tex` before building the full
expression checker. Take symbolic predicates and the literal context rules.

```text
A → B  Hello(x : Int | x < 0)
C → D  Hola(y : Int | y > x)
A → B  Bye(x' : Int | x' > 0)
C → D  Adios(y' : Int | y' < x')
end
```

1. Derive `Hola` first. The residual global still starts with `Hello`.
   Its context records pending knowledge of x for A and B and actual knowledge
   of y for C and D. C and D crossed a silent binding for x. A and B did
   nothing. Check all four contexts explicitly.
2. Take `Hello`. The pending entry must become actual in place. Compare
   against `Hello` then `Hola`. Do not impose equality of endpoint states
   with freshly projected states. Exhibit the common unique trace and silent
   suffixes of `semantics/example-abab-converge.tex`.
3. Check all six order-preserving interleavings. A failing derivation should
   identify the exact context update or convergence obligation. Keep the
   example as a Lean regression when predicates acquire their semantics.

This tests the reason for both pending knowledge and delayed convergence.
The first reusable result should be that successful global context expansion
projects to the corresponding local expansion at every role.

## Proof sequence

The numbers below describe proof dependencies. Allocate repository TODOs as
each stage starts. Each stage should compile independently with positive and
negative Lean examples.

### 1. Binding and knowledge

- Follow `syntax.tex`, `syntax/def.tex`, `typing-exp/expansion.tex` and
  `projection/gctx.tex`. Use `Fin n` for roles and intrinsically scoped
  recursion variables. Give data variables their own scope, including the
  additional value binder inside a refinement. Keep recursion signatures
  separate from value contexts.
- Prototype stable data identities in a shared finite scope with ordered
  contexts recording which identities are present. Prove scope extension
  and renaming before substitution. A position in one endpoint's current
  context cannot identify a payload across endpoints that have skipped
  different prefixes. Compare actions under coherent renaming, never by
  independently picking the next free index at each endpoint.
- Implement partial expansion with freshness, repeated entries, upgrades
  and conflicts exactly as tabulated. Prove lookup, projection of expansion
  and promotion of expansion. Test all three local multiplicities.

| Global entry | Role in knowledge set | Other role |
| --- | --- | --- |
| Actual | ω | 0 |
| Pending | 0̂ | 0 |

Global promotion removes hats while retaining role sets. Local promotion
makes even 0 unrestricted. These operations need distinct lemmas.

### 2. Projection and well-formedness

- Start with nonempty directed choices, distinct labels and no recursion.
  Define relational projection from `projection/gty.tex`. For a bystander
  present in every continuation retain a silent family of binders. For
  absence in every continuation return end. Reject mixed participation.
  Prove inversion. Compatibility peels silent families on either side and
  requires disjoint external labels from the same peer. Test overlapping
  labels, different peers and identical outputs as negative cases.
- In parallel with the symbolic experiment, implement Int and Bool,
  interpreted operators, selfification and subsumption from
  `typing-exp/rules.tex`. Define validity by quantifying over satisfying
  valuations in Lean. Prove weakening for new entries and multiplicities.
  Check that a third party can derive z = x from y = x and z = y while
  being unable to use x as a computational expression. No SMT axiom.
- Separate syntactic typing under the promoted global context from defined
  projection at every participant (`projection/wf.tex`, `projection.tex`).
  Check each payload in all required role contexts. Keep an empty refinement
  as a regression. A symbolic communication does not construct a value.

### 3. Synchronous semantics and forward simulation

- Transcribe `semantics/lts-gty.tex` and `semantics/lts-lty.tex`. Actions
  retain both roles, label, binder and refined type. Global commuting steps
  cross a **singleton** prefix with disjoint subjects using pending expansion.
  Locally, silent branches and unfolding precede visible steps. A configuration
  step synchronises exactly two entries and preserves its domain and all
  other entries. Prove knowledge, compatible-input disjointness and
  determinacy for a fixed action with the required syntax invariants.
- In `relating.tex`, distinguish a unique enabled visible action from a
  unique silent successor. Define convergence by a common trace of unique
  visible steps followed by arbitrary silent steps on the configuration
  side and unique silent steps on the projection side to the same state.
  Prove reflexivity, simulation from right to left and transitivity. Check
  the empty trace and a nonempty common prefix separately.
- Prove initial association. Participants must be present and converge to
  their projections. Extra entries must be at end. Prove forward simulation
  by cases on global reduction, then lift to finite traces. Separately prove
  preservation of well-formedness and symbolic progress (`semantics.tex`).
  Combine them to obtain progress for configurations associated with
  well-formed nonterminal globals. Do not infer fairness or process liveness.

### 4. Parameterised recursion

- Extend the preceding statements to closed, contractive recursion. Check
  a nonempty set of knowers within the body's participants. Check initial
  and update expressions at every knower. Other participants retain an
  irrelevant parameter and omit the computation. Test an update that only
  one of two knowers can compute.
- Unfold using the call's update as the next initialiser, refreshing inner
  binders and preserving references to the old parameter in the update.
  Prove renaming, weakening, recursion substitution, projection commuting
  with unfolding and preservation before lifting the finite simulation.
  Check freshening across independent steps and repeated iterations.
- Audit the recursion projection cases literally. Test a role absent from
  the body, a binder-only chain returning to itself and a jump to an outer
  binder. If a case is unspecified, isolate it with a witness before
  adopting any convention from another dialect.

### 5. Erasure and the classical bridge

This can start after stage 2 for finite types. Follow `erasing.tex`. Erase
predicates to base sorts and drop recursion data. Erase silent families by
merging their erased continuations. Prove that compatibility suffices for
that merge, then prove that successful refined projection implies successful
Chapter 2 projection with the erased result. Test a silent binary choice
that becomes a two-label external choice.

Compare Chapter 2 merge and binder rules with
[the existing plain projector](../Scoped/Projection.lean) before reusing it.
If they differ, state a bridge on their common fragment and exhibit the
difference. Keep erasure of transitions and reflection of behaviours as
separate questions. Erasure loses the predicates needed to validate values.

### 6. Investigate the converse

Start with the final example in `relating.tex`. After A sends x to B,
C and D still carry the silent prefix for x. B then sends y = x to C,
and C sends z = x to D. This witnesses a mismatch with immediate
reprojection, not by itself a counterexample to reverse simulation.

Search finite derivations for an associated configuration step with no
matching global successor. Separate arbitrary associated states from
states reachable by a common trace from projection. For the latter, try
indexing association by that history and tracking each role's outstanding
silent bindings. Prove initialisation and closure independently. Never put
the desired matching step into the invariant. Report a restricted theorem
or a checked counterexample with its exact hypotheses if the general
statement fails.

## Scope and review

Keep the thesis rules and proposed repairs separately named. For each
discrepancy retain a minimal Lean witness, the thesis source label and the
effect on downstream theorems. Check theorem dependencies with
`#print axioms`, run the repository build and tests, and compile the new
examples explicitly. Defer Session*, concrete payload execution, solver
integration, Scribble syntax and asynchronous queues until the synchronous
results are understood.
