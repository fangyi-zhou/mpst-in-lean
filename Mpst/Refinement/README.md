# Refined MPST in Lean

Import `Mpst.Refinement`. The synchronous theory follows Fangyi
Zhou, *Refining Multiparty Session Types*, Chapter 3. Source references are
relative to the thesis checkout at `f22bd83`, under `rmpst/`.

## What Lean proves

[Recursive operational correspondence](Runtime/Correspondence.lean) holds
in both directions for closed, formed, projectable sources. The theorem
`Recursive.Source.correspondence` matches symbolic payload identities and
predicates as well as channels and labels.

### Chapter 3 results

The names below are in `Mpst.Refinement.Recursive`.

| Statement | Lean result | Scope |
| --- | --- | --- |
| Preservation of well-formedness | [`Source.preservation`](Runtime/Preservation.lean) | Formation and structural projectability after every finite global run, including pending prefixes. |
| Global reduction progress | [`Sound.progress`](Runtime/Safety.lean) | Every nonterminal, formed runtime state has a step. |
| Matching a global step | [`Associated.forward`](Runtime/Correspondence.lean) | The same symbolic action preserves the revised association. |
| Converse conjecture | [`Associated.reverse`](Runtime/Correspondence.lean) | The reverse step holds for that same revised relation. |
| Erasure commutes with projection | [`Basic.commutes`](Erasure/Commutation.lean) | Syntactic equality for the repaired Chapter 2 projector. |
| Configuration progress and type safety | [`Source.typeSafety` and `Source.globalTypeSafety`](Runtime/Safety.lean) | From exact projections, all roles terminate or a rendezvous is enabled after each finite run. |

Three changes matter when comparing these statements to the thesis.
[Contextual participation](#contextual-participation-for-nested-loops)
keeps calls through silent prefixes. [Association](#convergence-and-association)
uses offer inclusion and context prefixes. The converse for the original
thesis relation remains open. [Erasure](#chapter-2-erasure-and-the-repaired-projection)
tests participation before merging branches of an absent role.

### Reading the recursive proofs

For the Chapter 3 results you can skip the finite development. Both
calculi use [contexts](Typing/Context.lean), [expressions](Typing/Expression.lean)
and [symbolic payloads](Typing/Payload.lean).

1. Start with [scoped syntax](Recursive/Syntax.lean), [projection](Recursive/Projection.lean)
   and [compatibility](Recursive/Compatibility.lean). [Formation](Recursive/Formation.lean)
   defines the source hypotheses.
2. Read the [runtime rules](Runtime/Semantics.lean). For preservation,
   follow [projection of pending prefixes](Runtime/Projection.lean) to
   [well-formedness preservation](Runtime/Preservation.lean).
3. For correspondence, read `Related`, `Associated` and `Step.effect` in
   [Association](Runtime/Association.lean), then `Associated.forward` and
   `Associated.reverse` in [Correspondence](Runtime/Correspondence.lean).
   [Safety](Runtime/Safety.lean) collects progress, termination and type safety.
4. [Convergence](Runtime/Convergence.lean) compares the thesis relation
   with the runtime invariant. [Erasure](Erasure/Commutation.lean) proves
   the separate result about Chapter 2 projection. Neither proof is a
   prerequisite for runtime correspondence.

The [overtaking example](../../examples/Refinement/Overtake.lean) follows
one recursive protocol through these runtime results.

### Finite protocols with named payloads

[Operational correspondence](Finite/Correspondence.lean) holds in **both directions**
for finite protocols from empty contexts. Every role must have a structural
silent projection. Each alternative carries one symbolic payload, and a name
may occur as a binder at most once on any path. Different alternatives can
reuse a name. The bisimulation matches the channel, label, binder identity
and predicate. It permits delayed knowledge at inactive roles.

1. [Contexts](Typing/Context.lean) implement ordered partial expansion and the
   three multiplicities. `project_expand` and `promote_expand` assume the
   global expansion succeeds. Projection can hide conflicts.
2. [Expressions](Typing/Expression.lean) are intrinsically sorted. The predicate
   binder is `none` and ambient variables are `some x`. `Typed.iff_exact`
   characterises typing by selfification and semantic entailment.
   `Typed.independent` proves independence from hidden values.
3. [Semantics](Finite/Semantics.lean) adds context updates to the
   [silent calculus](../Silent/README.md). Global commutation reserves
   pending bindings. Local silent selection adds an irrelevant binding.
   Neither executes a payload expression.
4. [Global bindings](Finite/Bindings.lean) and [endpoint bindings](Finite/Endpoint.lean)
   prove that every control step lifts. A future global name is fresh or
   reserved with its original type and knowledge set. Each endpoint binds
   fresh names along every path. These invariants hold initially and survive
   their respective transitions. This replaces the thesis convergence
   invariant. No claim of equivalence to Definition 3.47 is made.
5. [Knowledge](Finite/Knowledge.lean) proves that existing entries persist or
   upgrade on the corresponding communication. It also proves symbolic
   progress. [Predicate scope](Finite/Scope.lean) is preserved because expansion
   retains previously declared sorts even when a prefix is overtaken.
   [Well-formedness](Finite/Preservation.lean) combines these checks with
   projectability. `WellFormed.step` preserves all four obligations and
   `WellFormed.correspondence` supplies a projected network and bisimulation.

The correspondence proof works even without predicate scope checking.
The symbolic LTS records a predicate without requiring a satisfying value.
For example, an empty refinement can be well formed. Concrete implementation
progress would require a separate argument.

## Checked examples

- [Knowledge](../../examples/Refinement/Knowledge.lean) checks upgrades,
  conflicts, and projection hiding a global downgrade.
- [Hidden](../../examples/Refinement/Hidden.lean) uses a known y equal to
  hidden x and proves that reading x directly is impossible.
- [Hello](../../examples/Refinement/Hello.lean) uses the executable
  [linear projector](Finite/Linear.lean) on the four-message example below.

```text
A → B  Hello(x : Int | x < 0)
C → D  Hola(y : Int | y > x)
A → B  Bye(x' : Int | x' > 0)
C → D  Adios(y' : Int | y' < x')
end
```

When Hola goes first, A and B retain empty local contexts. C and D record
x at mode zero and y at mode omega. Hello upgrades x in place globally.
All six interleavings reach the same ordered global context. Removing Hello
and starting from Hola alone fails the predicate scope check.

## Parameterised projection and unfolding

[Finite/Loop.lean](Finite/Loop.lean) checks one closed parameterised binder with a
linear sequence of messages and a tail call. Each knower must participate
and type the initialiser and update. Identities are pairs of iteration
number and template variable. The new initialiser refers to the previous
iteration while the replacement body refers to fresh names.

The [checked loop example](../../examples/Refinement/Loop.lean) tests
Figure 3.3 (p. 41) against the syntactic occurrence definition in
`syntax.tex`. Consider a parameter known to A and B, initially 0,
with the body A → B : Foo . C → D : Bar . t⟨x + 1⟩.

- Under `Policy.syntactic`, A does not occur in the bare call. Projecting
  Bar onto A yields end. Local unfolding cannot restore the lost call.
  Global unfolding first makes A visible under Bar. The two projections
  differ, as proved by `literal_mismatch`. This tests that reading of the
  rules, without assuming that the thesis intended to exclude participation
  through a variable.
- Under `Policy.throughCall`, the tail inherits the participants of the
  target binder. `retains_call` proves that each participant keeps the call.
  `project_unfold` proves commutation for this template representation.
  The example also rejects an update that only one of two knowers can read.

### Contextual participation for nested loops

The proposed repair to Figure 3.3 gives each recursion variable two sets.
The first records who participates in the target loop. The second records
who knows its parameter. For each role, compute participation in a binder
body with its own back edge initially absent, retaining the support of
outer binders. Then project the body with the computed support. A call
projects to end outside that support, to a call with an update for a
knower, and to a call without an update for other participants.

- [Recursive/Syntax.lean](Recursive/Syntax.lean) uses separate de Bruijn scopes for
  payloads and parameters on one hand and recursion variables on the other.
  `occurs_fixed` proves the computed support is a fixed point.
  `occurs_inst` and `occurs_unfold` prove participation is stable.
- [Recursive/Projection.lean](Recursive/Projection.lean) proves that projection
  commutes with renaming and matching substitutions. Unfolding leaves the
  old parameter in scope for the update and weakens captured data under
  intervening binders.
- [Recursive/Compatibility.lean](Recursive/Compatibility.lean) checks distinct labels and
  pairwise compatibility at ∑. Definition 3.18 allows disjoint inputs
  from the same peer and peels ∑ on either side. It has no rule to look
  through a loop. `Projects.no_mixed` rules out partial participation.
  `Projects.unfolded` and `Projects.absent` preserve defined projection
  for retained and erased loops respectively.
- [Nested.lean](../../examples/Refinement/Nested.lean) tests an outer jump
  under an inner binder and separately checks a choice where C learns
  A's decision through B's disjoint labels. Omitting one notification
  makes C's projection undefined.

[Recursive/Formation.lean](Recursive/Formation.lean) packages a closed tree and a formation
derivation as `Source`. Each loop starts with a communication and uses
its own variable. This enforces contractiveness together with the thesis
restrictions on adjacent and unused binders. Each knower must participate.
Both initialisers and updates carry an expression of the declared sort,
typed at every knower. The parameter context weakens the whole refinement
under subsequent binders. Raw trees are shared with local projections,
where irrelevant arguments may be absent. `Source.Projectable` is separate
from formation, so a well-typed update alone cannot justify a silent choice.

[Recursive/Weakening.lean](Recursive/Weakening.lean) transports formation and semantic
entailment when data and recursion indices change. [Recursive/Substitution.lean](Recursive/Substitution.lean)
proves `Forms.unfolded` for an open loop. The old parameter enters the
world at index zero. Each restart uses the update at the call site and
weakens its declaration through any intervening binders. The proof also
preserves the use of each nested loop's own recursion variable.

### Recursive correspondence after erasure

[Recursive/Control.lean](Recursive/Control.lean) erases predicates to payload base sorts and
drops recursion arguments and variable identities. It keeps μ, calls and
∑. Erasure commutes with renaming, substitution and unfolding on both
global and local trees. Structural compatibility implies disjoint visible
inputs from the same peer after erasure.

[Recursive/Frontier.lean](Recursive/Frontier.lean) proves that a participating role reaches a
visible offer after finitely many silent prefixes and binders. A singleton
sum follows the participation witness. At a larger sum, compatibility
supplies a finite route in every other branch. The bound applies to one
offer and imposes no limit on iterations. Absence is preserved as well.

[Recursive/Bridge.lean](Recursive/Bridge.lean) proves `Projects.silent` for every structurally
projected tree closed in recursion variables. The proof uses induction
through silent sums and coinduction after visible actions. Consequently
`Source.control_correspondence` gives a bisimulation between the erased
global protocol and the network of erased projections. The decision example
in [Nested.lean](../../examples/Refinement/Nested.lean) instantiates it.

This result keeps silent sums. Chapter 2 erasure below must merge them.

### Recursive symbolic runtime

[Runtime/Semantics.lean](Runtime/Semantics.lean) names each newly entered parameter or payload
by its level. Indices shift under binders while levels stay fixed. A
singleton prefix overtaken by a disjoint step stays in a pending frame.
Its payload has a reserved level. Resuming the frame promotes the same
entry. Only the cursor uses the promoted world for typing.

- [Runtime/Preservation.lean](Runtime/Preservation.lean) proves `Step.change`.
  Each move preserves formation and previous actual entries, and makes the
  exact payload current. Global names stay consecutive.
- [Runtime/Control.lean](Runtime/Control.lean) projects moves to silent control
  and lifts each enabled global control move back to a symbolic step.
- [Runtime/Association.lean](Runtime/Association.lean) allows inputs retained from
  other alternatives. Every required offer determines its full payload
  and successor. This uses disjointness through ∑.
  `Associated.context` shows that each endpoint context is a prefix of
  the world projected onto its role, including the exact predicates and
  modes. A role waiting for a pending prefix has no entry for that message
  yet. An unrelated role can record it at mode zero.
- [Runtime/Correspondence.lean](Runtime/Correspondence.lean) combines the
  symbolic relation with the erased association. In reverse, the erased
  theorem finds an enabled action. Uniqueness at its sender recovers
  the precise predicate and identity. Local contexts grow in level order.
  Both directions extend to arbitrary finite runs.
- [Runtime/Safety.lean](Runtime/Safety.lean) proves configuration progress
  and type safety for exact projections. `Associated.progress` gives a joint
  step whenever global control is live. `Source.typeSafety` covers every
  finite configuration run, including the empty run. `Source.globalTypeSafety`
  supplies an associated configuration with progress after the same trace
  for every finite global run.

  The terminal case uses `Origin`. Each role's current local type is a
  projection of some global type, possibly a different one for each role.
  This property survives local moves, including silent prefixes and loop
  unfolding. At global termination, association rules out visible offers.
  A projected endpoint with no visible offer must be literally `stop`
  by the finite frontier lemma. Its final context is retained.
  This argument does not require reprojecting the current global state.
- [Overtake.lean](../../examples/Refinement/Overtake.lean) checks the run
  Bar, Bar, Foo, Foo of μt. A → B : Foo . C → D : Bar . t. The messages
  carry levels 2, 5, 1, 4. Levels 0 and 3 are loop parameters.

These are symbolic steps. They do not execute initialisers or updates,
or establish that a payload predicate has an inhabitant.

### Structural projectability after reduction

[Runtime/Projection.lean](Runtime/Projection.lean) defines projection through
pending messages. [Runtime/Preservation.lean](Runtime/Preservation.lean) proves preservation
independently of operational correspondence. `State.WellFormed` combines
`Sound` with the existence of a structural projection for every role.
`State.WellFormed.step` and `State.WellFormed.run` preserve both obligations.
`Source.preservation` starts from a formed, projectable source.

At a cursor the projection is exactly the scoped recursive judgement.
Selection inherits branch compatibility, and unfolding uses substitution
with contextual participation. A pending singleton cannot introduce a
new pair of alternatives to check. `State.cursorProjects_iff` proves that
projection through all pending prefixes succeeds exactly when projection
of the scoped continuation succeeds.

A pending message already has a reserved level. `RuntimeLocal` keeps the
label and stamped payload in a prefix over the scoped local continuation.
The sender and receiver get the corresponding action. A bystander gets
a silent prefix if it participates later and otherwise stays at end.
`State.Projects.silent` verifies the result against the structural
projection of erased global control. The overtaking example checks both
the sender and a bystander at the intermediate state with two pending
messages.

This is preservation for the repaired symbolic runtime. It does not
identify the reprojected type with the running endpoint, which can
retain earlier alternatives or have a shorter knowledge context.

## Chapter 2 erasure and the repaired projection

[Erasure.lean](../../examples/Refinement/Erasure.lean) exhibits a conflict
between contextual participation and the bottom-up rules in
`background/projection.tex`. Consider the following protocol with an
integer parameter known to A and initialised and updated to zero.

```text
C → A : Start .
μt. A → B : { Again . t, Quit . end }
```

C participates in the protocol but has finished before the loop.
The repaired refined projection gives C a send to A followed by end.
Erasing that local type leaves the same send. Chapter 2 projects both
continuations of the A → B choice first. These are t and end. Neither
plain nor full syntactic merge defines t ⊔ end. Projecting the loop body
therefore fails before the binder rule can collapse a noncontractive
projection. The absent-role case of `rmpst/erasing.tex` cannot assume
that every absent continuation projects to end under Chapter 2.

The theorem `mismatch` quantifies over any projector satisfying the
necessary clauses in `BottomUp`. It concerns the repaired refined rules.
It does not assume a resolution of the original Figure 3.3 overlap.
The repository plain projector tests observability before descending
under μ and succeeds here. Graph full projection succeeds too, with a
vacuous μ around the send. A separate example checks a binary choice
whose disjoint notifications merge only under full projection.

### Repair and theorem

[Erasure/Projection.lean](Erasure/Projection.lean) computes participation directly
on the erased global syntax. For μt.G it tests G with t marked absent and
the enclosing recursion variables retaining their contextual support.
If the role is absent, projection immediately returns end. Otherwise it
keeps μ and projects G with t marked present. A bystander with no future
participation also projects to end. A live bystander's alternatives are
marked for merging. The algorithm has no access to the refinement context.

[Erasure/Merge.lean](Erasure/Merge.lean) implements Chapter 2 syntactic full merge
on distinct-label menus. Shared labels require identical base sorts and
recursively mergeable continuations. Input menus take the union, and
output menus require equal domains. The proof shows that compatible
silent alternatives erase to disjoint inputs from the same peer, even
through nested ∑. A singleton simply returns its continuation.

[Erasure/Commutation.lean](Erasure/Commutation.lean) proves `Basic.commutes` for every
defined structural projection, including open types with a shared
participation environment. For closed types use `Fin.elim0`. Given
`Projects r env known g x`, Lean constructs a common successful result.

```lean
∃ out, Basic.eraseLocal x = some out ∧
       Basic.project r env (erase g) = some out
```

The equality is syntactic. The theorem concerns the repaired projector
and leaves the existing plain and graph projectors unchanged. The
`repaired` example checks C's exact send followed by end, while merging
t with end directly still fails. [Nested.lean](../../examples/Refinement/Nested.lean)
also checks a retained loop whose two notifications merge into one input.

## Convergence and association

[Runtime/Convergence.lean](Runtime/Convergence.lean) formalises the local judgement in
`rmpst/relating.tex` (Definition 3.47) for fresh-level endpoints. Both
sides follow a common trace of unique visible actions. The left may then
take any silent path and the right only unique silent steps, reaching
identical endpoints with identical contexts. Visible uniqueness concerns
the action. Silent uniqueness concerns the successor.

`Converges.simulation` proves the right-to-left simulation for structurally
valid right endpoints. For the empty common trace, `silent_includes`
gives the offer inclusion used by the recursive correspondence proof
when the left endpoint is structurally valid. The general implication
fails because a nonempty trace can postpone agreement until after a
visible action. Context prefix agreement alone does not close that gap.

### Counterexample to transitivity

[Runtime/Convergence.lean in the examples](../../examples/Refinement/Convergence.lean)
checks `not_transitive` for ordered, structurally valid endpoints. Write
?i for a singleton input from B with label i. All payloads are integers
with predicate true. Each ∑ retains an irrelevant payload binding.

```text
P = ∑{0 ↦ ?0.end, 1 ↦ ?1.end}
Q = ∑{0 ↦ ?0.end}
X = ∑{0 ↦ ?0.P,   1 ↦ ?1.end}
Y = ?0.P
Z = ?0.Q
```

X starts in the empty context. Y and Z both have the irrelevant entry
introduced by the first silent choice. Every sum has compatible branches.

1. X converges with Y via the empty visible trace and silent branch 0.
2. Y converges with Z via their unique input ?0. P can silently choose
   branch 0 and Q must do so. Their endpoints and contexts then agree.
3. X cannot converge with Z. It offers both ?0 and ?1, ruling out any
   nonempty unique trace. An empty trace would give identical successors
   for Z's ?0 by `silent_match` and determinism. X reaches P and Z reaches
   Q, which differ even in the inputs they offer.

The last step of `rmpst/semantics/converge-trans.tex` puts arbitrary
silent steps before a remaining unique visible trace. A visible action
unique after those silent steps can have a competitor beforehand.
The witness also proves `¬ Includes Y Z` despite convergence and equal
initial contexts. This invalidates the general transitivity lemma used
in `rmpst/semantics/global-to-local.tex` for a bystander. It does not
refute the correspondence conclusion. The Lean proof uses transitivity
of `Includes` and the erased control association independently.

### Restricted composition suffices for the bystander

The use at `rmpst/semantics/global-to-local.tex` lines 153–194 only
needs composition on the right with one silent step. With Definition
3.47 unchanged, `Converges.post_tau` proves that if X converges with Y
and Y ⇝ Z, then X converges with Z, provided Y is structurally valid.

- For an empty common trace, extend the left path if the right path
  is empty. Otherwise the first unique silent step on the right must
  be the step to Z.
- For a nonempty common trace, Y offers a unique first visible action.
  Two distinct silent alternatives would give disjoint visible offers
  by compatibility and productivity. The silent step is therefore
  unique, and removing it preserves the unique visible action.

`Converges.post_silent` iterates this argument. `Converges.bystander`
instantiates it with the projected world after a choice, including the
selected payload at mode zero. This repairs the cited use of transitivity.
It does not assert that every other case of the thesis proof follows
from the same lemma.

### Comparing convergence with association

`Converges.common` shows that both endpoint contexts are prefixes of a
common history. By `Converges.prefix_iff`, the actual context is a prefix
of the projected one exactly when its length is at most the projected
length, assuming convergence. The direction matters. In the example
`Converges Y delayed`, the right endpoint still has a unique silent step
to take, so its history is shorter.

At a global cursor, `Related.at_cursor` characterises the symbolic part
of association by this directed prefix together with `Includes` against
the projected endpoint. Each required offer must match with the same
payload and immediate successor. Even with equal contexts the two
judgements are incomparable, as checked in
[the convergence examples](../../examples/Refinement/Convergence.lean).

- `converges_without_relation` uses the sound cursor `stateZ`. Its
  projection onto C is Z. Y converges with Z but fails the successor
  check after input 0.
- `relation_without_convergence` widens C's input from label 0 to
  labels 0 and 1. This preserves the required offer but removes the
  unique first move. Neither endpoint has a silent step.
  `wide_associated` also checks the full network association with
  the other roles projected exactly. This compares states and makes
  no claim that the widened network is reachable from exact projection.

## Scope

The proofs concern synchronous symbolic types. They do not verify
Session*, concrete payload execution, a solver, Scribble syntax or FIFO
queues. The [refinement examples](../../examples/README.md#refined-protocols)
include the counterexamples that motivate the repairs.
