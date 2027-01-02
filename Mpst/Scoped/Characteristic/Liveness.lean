import Mpst.Scoped.Characteristic.FairRound
import Mpst.Scoped.Async.RoundProgress

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "Cfg" => Async.Configuration n Label SortName

private def AtRound (hole : Fin n) (valid : L → Prop) (state : Cfg) : Prop :=
  ∃ source global, valid source ∧ characteristic hole source = some global ∧
    Async.HalfProjectsConfiguration (Async.initial global) state

private theorem atRound_empty {hole : Fin n} {valid : L → Prop} {state : Cfg}
    (ready : AtRound hole valid state) : state.queues = Cfsm.emptyQueues := by
  obtain ⟨_, global, _, _, projected⟩ := ready
  exact projected.2.unique (Async.initial_projects_queues global)

private theorem characteristic_normalizes (hole : Fin n) {valid : L → Prop}
    (progress : ∀ current, valid current → ∃ head, Local.observes current head ∧
      ∀ alt ∈ head.alternatives, valid alt.next) :
    Async.NormalizesRounds (AtRound hole valid) := by
  rintro run ⟨source, before, active, encoded, projected⟩ fair
  obtain ⟨head, ⟨raw, exposed, shape⟩, continues⟩ := progress source active
  cases raw with
  | «end» =>
    left
    obtain ⟨globalHead, built, atHead⟩ := characteristic_exposes exposed encoded
    have same : (.end : G) = globalHead := Option.some.inj built
    subst globalHead
    exact fun role => Async.projected_end_of_exposes atHead projected role
  | var index => exact index.elim0
  | mu => cases shape
  | branch guard label sorts first rest =>
    obtain ⟨direction, peer⟩ := guard
    right
    obtain ⟨ordered, next, continuation, different, picked, payload, begins, nextFair, reorder,
      moved, converted, trace, preserves⟩ := fair_characteristic_round exposed encoded projected fair
    let events := Async.rendezvousTrace (roundTrace hole direction peer different picked payload)
    have validNext : valid next := by
      obtain ⟨actual, observed, step⟩ := Local.observes_step_iff.mpr moved
      have original : Local.observes source head := ⟨_, exposed, shape⟩
      obtain same := Local.observes_functional observed original
      subst actual
      cases step with
      | choose member => exact continues _ member
    exact ⟨ordered, events, begins, nextFair, reorder, trace, ⟨next, continuation, validNext, converted, preserves⟩,
      characteristic_round_participation hole direction peer different picked payload⟩

/-- All fair runs of the characteristic FIFO configuration complete its
waiting inputs and consume all queued messages. -/
theorem characteristic_live [DecidableEq Label] {hole : Fin n} {source : L} {global : G} {state : Cfg}
    (encoded : characteristic hole source = some global) (guarded : source.guarded)
    (distinct : source.distinctLabels)
    (projected : Async.HalfProjectsConfiguration (Async.initial global) state) :
    Cfsm.Live Async.Configuration.step Async.Configuration.queues
      (fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender) state := by
  obtain ⟨valid, active, views⟩ := Local.validated_observations guarded distinct
  have progress : ∀ current, valid current → ∃ head, Local.observes current head ∧
      ∀ alt ∈ head.alternatives, valid alt.next := by
    intro current ready
    obtain ⟨head, observed, _, future⟩ := views current ready
    exact ⟨head, observed, future⟩
  exact Async.live_of_normalizes_rounds (characteristic_normalizes hole progress) (fun _ => atRound_empty)
    ⟨source, global, active, encoded, projected⟩

end Mpst.Scoped.Global
