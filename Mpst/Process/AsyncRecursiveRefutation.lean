import Mpst.Process.AsyncCharacteristic
import Mpst.Scoped.CharacteristicTestRefinement

namespace Mpst.Process.Async

open Scoped (Global Local)
open Scoped.Local.Async (Follows Prunes Refines Tree)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName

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
  exact rejects _ tested (atHole ▸ followsOutput) followsTester related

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

end Mpst.Process.Async
