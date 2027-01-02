import Mpst.Process.Async.Preciseness.Characteristic
import Mpst.Process.Async.ExecutionPath
import Mpst.Process.Async.Pruning.OutputPruningCut
import Mpst.Scoped.Async.Pruning.Support
import Mpst.Scoped.Characteristic.Replay.TestRefinement
import Mpst.Scoped.Pruning.CompiledPruning

namespace Mpst.Process.Async

open Scoped (Global Local)
open Scoped.Local.Async (Action AsyncSub AsyncSubtype Follows Path Prunes Refines Tree)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Linear" => Path (Action (Fin n) Label SortName)

private theorem exists_nonlive_replacement_of_separating_executions [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected policy tester : L}
    {program : Proc (Fin n) Label Value 0}
    (candidateTyped : Typed program candidate) (policyTyped : Typed program policy)
    (policyValid : policy.guarded ∧ policy.distinctLabels ∧ Global.peersDistinct hole policy)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (expectedFits : Sync.Refines expected tester)
    (rejects : ∀ first last, ExecutesPath program first → Follows Local.observes tester last →
      ¬ Refines first last) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  obtain ⟨global, encoded⟩ := Global.characteristic_defined hole testerValid.2.2
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Global.characteristic_configuration encoded testerValid.1 testerValid.2.1
  let context : Sync.Context n Label Value := ⟨hole, fun role _ => characteristic value (endpoints role)⟩
  have accepts : Accepts context Cfsm.emptyQueues expected :=
    characteristic_fifo_accepts value encoded testerValid.1 testerValid.2.1 testerValid.2.2
      expectedValid expectedFits projected aligned
  refine ⟨context, rfl, accepts, ?_⟩
  intro replacement
  let network : Configuration n Label Value := ⟨context.plug program, Cfsm.emptyQueues⟩
  let types := replaceEndpoint (.initial endpoints) hole policy
  have typed : network.Implements types := by
    refine ⟨?_, fun _ => rfl⟩
    intro role
    by_cases atHole : role = hole
    · subst role
      simpa [network, types, context, Sync.Context.plug, replaceEndpoint] using policyTyped
    · simpa [network, types, context, Sync.Context.plug, replaceEndpoint, Scoped.Async.Configuration.initial, atHole]
        using characteristic_typed value (endpoints role)
  obtain ⟨execution, starts, fair⟩ := Configuration.exists_fair network
  have live : ProcessLive network := replacement accepts program candidateTyped
  obtain ⟨erased, begins, events, implements⟩ :=
    Configuration.execution_preservation execution (starts.symm ▸ typed)
  have erasedFair := Configuration.erased_fair fair events implements
  have erasedLive := erased_execution_live (live execution starts fair) events implements
  have peers : Global.CharacteristicPeers hole tester (erased.states 0).endpoints := by
    intro role outside
    simpa [begins, types, replaceEndpoint, Scoped.Async.Configuration.initial, outside] using projected role
  have unique (role : Fin n) (outside : role ≠ hole) :
      Local.Unambiguous ((erased.states 0).endpoints role) := by
    obtain ⟨guarded, labels, _⟩ :=
      Global.characteristicEndpoint_valid testerValid.1 testerValid.2.1 testerValid.2.2 (peers role outside)
    exact Local.Unambiguous.of_validated guarded labels
  have atHole : (erased.states 0).endpoints hole = policy := by simp [begins, types, replaceEndpoint]
  have empty : (erased.states 0).queues = Cfsm.emptyQueues := by rw [begins]; rfl
  obtain ⟨tested, followsTester, followsOutput, related⟩ :=
    Global.characteristic_refinement_of_live testerValid peers empty unique (atHole.symm ▸ policyValid)
      erasedFair erasedLive
  have beginsProgram : (execution.states 0).programs hole = program := by
    simp [starts, network, context, Sync.Context.plug]
  have validOutput : Local.Unambiguous ((erased.states 0).endpoints hole) :=
    atHole.symm ▸ Local.Unambiguous.of_validated policyValid.1 policyValid.2.1
  have runs := Configuration.erased_endpoint_executesPath events implements hole validOutput followsOutput 0
  exact rejects _ tested (beginsProgram ▸ runs) followsTester related

/-- A separating characteristic tester and a program implementing both
the candidate and its chosen output policy give a concrete replacement
that violates fair FIFO liveness. The policy and tester may recurse. -/
theorem exists_nonlive_replacement_of_separating_tester [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected policy tester : L}
    {program : Proc (Fin n) Label Value 0}
    (candidateTyped : Typed program candidate) (policyTyped : Typed program policy)
    (policyValid : policy.guarded ∧ policy.distinctLabels ∧ Global.peersDistinct hole policy)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (expectedFits : Sync.Refines expected tester)
    (rejects : ∀ first last, Follows Local.observes policy first → Follows Local.observes tester last →
      ¬ Refines first last) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected :=
  exists_nonlive_replacement_of_separating_executions value candidateTyped policyTyped policyValid testerValid
    expectedValid expectedFits (fun first last executes => rejects first last (executes.typed_follows policyTyped))

/-- If resolution in the relevant directions leaves each endpoint's path
set unchanged, the expected endpoint itself is a separating tester for
every failed comparison. The endpoints can have infinitely many paths. -/
theorem preciseness_of_singleton_menus [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (singleOutputs : Local.Async.SingletonMenus Local.observes .send candidate)
    (singleInputs : Local.Async.SingletonMenus Local.observes .receive expected) :
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  constructor
  · intro subtype context _ queues
    exact liveReplacementAt_of_async_subtype subtype candidateValid.1 candidateValid.2.1
  · intro preserves
    apply Classical.byContradiction
    intro failed
    obtain ⟨output, out, input, inp, rejects⟩ := AsyncSub.not_iff.mp failed
    have separates : ∀ first last, Follows Local.observes candidate first →
        Follows Local.observes expected last → ¬ Refines first last := by
      intro first last walks tested
      exact rejects first last
        (out.retains_path_of_singleton_menus Local.observes_functional singleOutputs walks)
        (inp.retains_path_of_singleton_menus Local.observes_functional singleInputs tested)
    obtain ⟨context, atHole, _, nonlive⟩ := exists_nonlive_replacement_of_separating_tester value
      (characteristic_typed value candidate) (characteristic_typed value candidate)
      candidateValid expectedValid expectedValid (.inl rfl) separates
    exact nonlive (preserves context atHole Cfsm.emptyQueues)

/-- A regular input pruning and a syntax-directed output policy suffice
for an operational witness if all their maximal SISO comparisons fail. -/
theorem exists_nonlive_replacement_of_regular_input_policy [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected policy : L}
    (output : OutputPruning candidate policy)
    (policyValid : policy.guarded ∧ policy.distinctLabels ∧ Global.peersDistinct hole policy)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (graph : Local.Graph (Fin n) Label SortName) (root : graph.State)
    (wellFormed : graph.WellFormed)
    (noSelf : ∀ state direction peer first rest, graph.head state = .choice direction peer first rest → hole ≠ peer)
    (input : Prunes .receive Local.observes expected (Tree.ofHeads graph.head root))
    (rejects : ∀ first last, Follows Local.observes policy first →
      Follows Tree.observes (Tree.ofHeads graph.head root) last → ¬ Refines first last) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  have testerValid : (graph.reify root).guarded ∧ (graph.reify root).distinctLabels ∧
      Global.peersDistinct hole (graph.reify root) :=
    ⟨graph.reify_guarded root, graph.reify_distinct wellFormed root, graph.reify_peersDistinct hole noSelf root⟩
  have expectedFits : Sync.Refines expected (graph.reify root) :=
    .inr ⟨input.receive_reified_sync, Local.Unambiguous.of_validated expectedValid.1 expectedValid.2.1⟩
  apply exists_nonlive_replacement_of_separating_tester value (output.characteristic_typed value)
    (characteristic_typed value policy) policyValid testerValid expectedValid expectedFits
  intro first last followsPolicy followsTester
  exact rejects first last followsPolicy
    (followsTester.of_bisimilar Local.observes_functional (Local.Async.reify_bisimilar_unfolding graph root))

/-- A recursive tester separates the candidate when every comparison
fails after the output prefix and suffix restrictions required at its
cuts. The program's output choices may vary across unfolded visits. -/
theorem exists_nonlive_replacement_of_covering_output_cuts [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected tester : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (testerValid : tester.guarded ∧ tester.distinctLabels ∧ Global.peersDistinct hole tester)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (expectedFits : Sync.Refines expected tester) {output : Tree (Fin n) Label SortName}
    (pruning : Prunes .send Local.observes candidate output) (depth : Nat)
    (cuts : output.ForallAtCut Tree.HasCoveringPath depth)
    (rejects : ∀ witness first last, Follows Tree.observes output witness →
      Path.Restricts depth witness first → Follows Local.observes tester last → ¬ Refines first last) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  obtain ⟨program, typed, follows⟩ := exists_typed_following_pruning_with_covering_cuts value pruning depth cuts
  apply exists_nonlive_replacement_of_separating_executions value typed typed candidateValid testerValid
    expectedValid expectedFits
  intro first last executes tested
  obtain ⟨witness, chosen, restricted⟩ := follows.restricts_of_executes executes
  exact rejects witness first last chosen restricted tested

/-- A subtype refutation preserved by finite cut restrictions yields a
concrete counterexample. The regular tester can use different witnesses
for different suffix action sets. The program realizes the covering output
cuts directly in the candidate. -/
theorem exists_nonlive_replacement_of_output_cuts [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    {output input : Tree (Fin n) Label SortName}
    (prunesOutput : Prunes .send Local.observes candidate output)
    (prunesInput : Prunes .receive Local.observes expected input)
    (outputDepth inputDepth : Nat)
    (outputCuts : output.ForallAtCut Tree.HasCoveringPath outputDepth)
    (rejects : ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
      ∀ actual tested, Path.Restricts outputDepth first actual → Path.Restricts inputDepth last tested →
        ¬ Refines actual tested) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  obtain ⟨control, compiled⟩ := Scoped.Control.compile_accepts expectedValid.1 expectedValid.2.1
  have represented := (Scoped.Control.compile_prunes_iff compiled).mp prunesInput
  obtain ⟨graph, root, wellFormed, prunesRegular, restricts⟩ :=
    Local.Async.exists_regular_pruning_preserving_suffix_action_sets
      control.toLocal control.start .receive control.toLocal_wellFormed inputDepth represented
  have regular := (Scoped.Control.compile_prunes_iff compiled).mpr prunesRegular
  let tester := graph.reify root
  have guarded : tester.guarded := graph.reify_guarded root
  have labels : tester.distinctLabels := graph.reify_distinct wellFormed root
  have distinct : Global.peersDistinct hole tester := by
    apply Local.Async.allGuards_of_maximal_paths guarded labels
    intro path follows index action seen
    have regularPath := (Local.Async.follows_reified_iff graph root path).mp follows
    exact (regular.source_path regularPath).allGuards expectedValid.2.2 seen
  have expectedFits : Sync.Refines expected tester :=
    .inr ⟨regular.receive_reified_sync, Local.Unambiguous.of_validated expectedValid.1 expectedValid.2.1⟩
  apply exists_nonlive_replacement_of_covering_output_cuts value candidateValid ⟨guarded, labels, distinct⟩
    expectedValid expectedFits prunesOutput outputDepth outputCuts
  intro witness actual tested outputPath outputRestricted followsTester
  obtain ⟨original, inputPath, inputRestricted⟩ :=
    restricts tested ((Local.Async.follows_reified_iff graph root tested).mp followsTester)
  exact rejects witness original outputPath inputPath actual tested outputRestricted inputRestricted

/-- A subtype refutation preserved by finite covering cuts on both prunings
yields a concrete replacement that violates fair FIFO liveness. -/
theorem exists_nonlive_replacement_of_covering_cuts [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    {output input : Tree (Fin n) Label SortName}
    (prunesOutput : Prunes .send Local.observes candidate output)
    (prunesInput : Prunes .receive Local.observes expected input)
    (outputDepth inputDepth : Nat)
    (outputCuts : output.ForallAtCut Tree.HasCoveringPath outputDepth)
    (_inputCuts : input.ForallAtCut Tree.HasCoveringPath inputDepth)
    (rejects : ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
      ∀ actual tested, Path.Restricts outputDepth first actual → Path.Restricts inputDepth last tested →
        ¬ Refines actual tested) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected :=
  exists_nonlive_replacement_of_output_cuts value candidateValid expectedValid prunesOutput prunesInput
    outputDepth inputDepth outputCuts rejects

/-- Finite families of maximal paths in a refuting pair of prunings
give an operational counterexample, even when those paths are infinite. -/
theorem exists_nonlive_replacement_of_finite_path_refutations [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    {output input : Tree (Fin n) Label SortName}
    (prunesOutput : Prunes .send Local.observes candidate output)
    (prunesInput : Prunes .receive Local.observes expected input)
    (outputPaths inputPaths : List Linear)
    (listsOutput : ∀ path, Follows Tree.observes output path → path ∈ outputPaths)
    (listsInput : ∀ path, Follows Tree.observes input path → path ∈ inputPaths)
    (rejects : ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
      ¬ Refines first last) :
    ∃ context : Sync.Context n Label Value,
      context.hole = hole ∧ Accepts context Cfsm.emptyQueues expected ∧
        ¬ LiveReplacementAt context Cfsm.emptyQueues candidate expected := by
  obtain ⟨outputDepth, inputDepth, outputCuts, _, preserves⟩ :=
    Local.Async.exists_covering_cuts_of_finite_paths outputPaths inputPaths listsOutput listsInput rejects
  exact exists_nonlive_replacement_of_output_cuts value candidateValid expectedValid prunesOutput prunesInput
    outputDepth inputDepth outputCuts preserves

/-- Fair FIFO liveness characterizes asynchronous subtyping between
validated endpoints with finitely many maximal paths. The endpoints may
recurse, and the listed paths may be infinite. -/
theorem preciseness_of_finitely_many_maximal_paths [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected)
    (candidatePaths expectedPaths : List Linear)
    (listsCandidate : ∀ path, Follows Local.observes candidate path → path ∈ candidatePaths)
    (listsExpected : ∀ path, Follows Local.observes expected path → path ∈ expectedPaths) :
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  constructor
  · intro subtype context _ queues
    exact liveReplacementAt_of_async_subtype subtype candidateValid.1 candidateValid.2.1
  · intro preserves
    apply Classical.byContradiction
    intro failed
    obtain ⟨output, prunesOutput, input, prunesInput, rejects⟩ := AsyncSub.not_iff.mp failed
    obtain ⟨context, atHole, _, nonlive⟩ :=
      exists_nonlive_replacement_of_finite_path_refutations value candidateValid expectedValid
        prunesOutput prunesInput candidatePaths expectedPaths
        (fun path follows => listsCandidate path (prunesOutput.source_path follows))
        (fun path follows => listsExpected path (prunesInput.source_path follows)) rejects
    exact nonlive (preserves context atHole Cfsm.emptyQueues)

end Mpst.Process.Async
