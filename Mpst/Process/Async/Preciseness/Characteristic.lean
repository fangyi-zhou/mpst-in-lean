import Mpst.Process.Async.SynchronousRefinement
import Mpst.Process.Sync.Tests
import Mpst.Scoped.Characteristic.Liveness
import Mpst.Scoped.Characteristic.Validation
import Mpst.Scoped.Pruning.RecursionFreePruning

namespace Mpst.Process.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type} [DecidableEq Label]

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "Types" => Scoped.Async.Configuration n Label SortName

/-- A characteristic FIFO environment stays live when the hole holds a
validated synchronous subtype of the tested endpoint. -/
theorem characteristic_fifo_environment
    {hole : Fin n} {tested expected : L} {global : G} {endpoints : Scoped.Async.Endpoints n Label SortName}
    (encoded : Scoped.Global.characteristic hole tested = some global)
    (guarded : tested.guarded) (unique : tested.distinctLabels) (peers : Scoped.Global.peersDistinct hole tested)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tested)
    (projected : ∀ role, Scoped.Global.characteristicEndpoint hole role tested = some (endpoints role))
    (aligned : Scoped.Async.HalfProjectsConfiguration (Scoped.Async.initial global) (.initial endpoints)) :
    let environment := replaceEndpoint (.initial endpoints) hole expected
    ValidEndpoints environment.endpoints ∧ TypeLive environment := by
  have testedAtHole : endpoints hole = tested := by
    have atHole := projected hole
    simpa [Scoped.Global.characteristicEndpoint, eq_comm] using atHole
  let original : Types := .initial endpoints
  let candidate := replaceEndpoint original hole expected
  have live : TypeLive original := Scoped.Global.characteristic_live encoded guarded unique aligned
  have liveCandidate : TypeLive candidate := by
    apply live.of_sync_refines (actual := candidate) rfl
    intro role
    by_cases here : role = hole
    · subst role
      simpa [replaceEndpoint, candidate, original, Scoped.Async.Configuration.initial, testedAtHole] using refines
    · have same : (candidate.endpoints role) = original.endpoints role := by
        simp [replaceEndpoint, candidate, here]
      exact .inl same
  refine ⟨?_, liveCandidate⟩
  intro role
  by_cases here : role = hole
  · subst role
    simpa [replaceEndpoint, candidate] using expectedValid
  · have valid := Scoped.Global.characteristicEndpoint_valid guarded unique peers (projected role)
    simpa [replaceEndpoint, candidate, original, Scoped.Async.Configuration.initial, here] using valid

/-- The peers of a characteristic protocol accept its hole type and any
validated synchronous subtype. An input pruning can thus restrict the
characteristic test to selected inputs of the expected endpoint. -/
theorem characteristic_fifo_accepts (value : ∀ sort, Value sort)
    {hole : Fin n} {tested expected : L} {global : G} {endpoints : Scoped.Async.Endpoints n Label SortName}
    (encoded : Scoped.Global.characteristic hole tested = some global)
    (guarded : tested.guarded) (unique : tested.distinctLabels) (peers : Scoped.Global.peersDistinct hole tested)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct hole expected)
    (refines : Sync.Refines expected tested)
    (projected : ∀ role, Scoped.Global.characteristicEndpoint hole role tested = some (endpoints role))
    (aligned : Scoped.Async.HalfProjectsConfiguration (Scoped.Async.initial global) (.initial endpoints)) :
    Accepts (⟨hole, fun role _ => characteristic value (endpoints role)⟩ : Sync.Context n Label Value)
      Cfsm.emptyQueues expected := by
  let environment := replaceEndpoint (.initial endpoints) hole expected
  obtain ⟨valid, live⟩ :=
    characteristic_fifo_environment encoded guarded unique peers expectedValid refines projected aligned
  refine ⟨fun _ _ => rfl, environment.endpoints, by simp [replaceEndpoint, environment], valid, live, ?_⟩
  intro role elsewhere
  simpa [replaceEndpoint, environment, Scoped.Async.Configuration.initial, elsewhere] using
    characteristic_typed value (endpoints role)

/-- Every validated local type has a characteristic FIFO context that
accepts it. -/
theorem exists_characteristic_fifo_context (value : ∀ sort, Value sort)
    {hole : Fin n} {tested : L} (guarded : tested.guarded) (unique : tested.distinctLabels)
    (peers : Scoped.Global.peersDistinct hole tested) :
    ∃ context : Sync.Context n Label Value, context.hole = hole ∧ Accepts context Cfsm.emptyQueues tested := by
  obtain ⟨global, encoded⟩ := Scoped.Global.characteristic_defined hole peers
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Scoped.Global.characteristic_configuration encoded guarded unique
  exact ⟨⟨hole, fun role _ => characteristic value (endpoints role)⟩, rfl,
    characteristic_fifo_accepts value encoded guarded unique peers ⟨guarded, unique, peers⟩
      (.inl rfl) projected aligned⟩

/-- Reify a finite presentation of a single-input pruning and use its
characteristic peers to test the original expected type. -/
theorem exists_characteristic_fifo_context_of_regular_input (value : ∀ sort, Value sort)
    {hole : Fin n} {expected : L} (graph : Scoped.Local.Graph (Fin n) Label SortName) (state : graph.State)
    (expectedValid : expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct hole expected)
    (wellFormed : graph.WellFormed)
    (noSelf : ∀ state direction peer first rest, graph.head state = .choice direction peer first rest → hole ≠ peer)
    (decomposition : Scoped.Local.Async.Prunes .receive Scoped.Local.observes expected
      (Scoped.Local.Async.Tree.ofHeads graph.head state)) :
    ∃ endpoints : Scoped.Async.Endpoints n Label SortName,
      (∀ role, Scoped.Global.characteristicEndpoint hole role (graph.reify state) = some (endpoints role)) ∧
        Accepts (⟨hole, fun role _ => characteristic value (endpoints role)⟩ : Sync.Context n Label Value)
          Cfsm.emptyQueues expected := by
  have guarded := graph.reify_guarded state
  have labels := graph.reify_distinct wellFormed state
  have peers := graph.reify_peersDistinct hole noSelf state
  obtain ⟨global, encoded⟩ := Scoped.Global.characteristic_defined hole peers
  obtain ⟨endpoints, _, projected, aligned⟩ :=
    Scoped.Global.characteristic_configuration encoded guarded labels
  refine ⟨endpoints, projected, characteristic_fifo_accepts value encoded guarded labels peers expectedValid ?_
      projected aligned⟩
  exact .inr ⟨decomposition.receive_reified_sync,
    Scoped.Local.Unambiguous.of_validated expectedValid.1 expectedValid.2.1⟩

/-- An input pruning of a recursion-free expected type gives a finite
characteristic tester with exactly the selected maximal paths. -/
theorem exists_finite_characteristic_tester {hole : Fin n} {expected : L}
    {tree : Scoped.Local.Async.Tree (Fin n) Label SortName}
    (finite : expected.recursionFree)
    (valid : expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct hole expected)
    (pruned : Scoped.Local.Async.Prunes .receive Scoped.Local.observes expected tree) :
    ∃ tester : L, tester.recursionFree ∧
      (tester.guarded ∧ tester.distinctLabels ∧ Scoped.Global.peersDistinct hole tester) ∧
      Sync.Refines expected tester ∧
      Scoped.Local.Bisimilar Scoped.Local.Async.Tree.observes Scoped.Local.observes tree tester := by
  obtain ⟨tester, recursionFree, guarded, labels, peers, bisimilar⟩ :=
    pruned.exists_finite_representation finite valid.2.1 valid.2.2
  refine ⟨tester, recursionFree, ⟨guarded, labels, peers⟩, .inr ⟨?_, ?_⟩, bisimilar⟩
  · exact pruned.receive_sync.trans Scoped.Local.Async.Tree.observes_functional bisimilar.half.sync
  · exact Scoped.Local.Unambiguous.of_validated valid.1 valid.2.1

end Mpst.Process.Async
