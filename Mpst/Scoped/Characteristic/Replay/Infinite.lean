import Mpst.Scoped.Characteristic.Replay.Hole
import Mpst.Scoped.Async.Execution.FairPrefix
import Mpst.Theory.Fifo.ExecutionLimit

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
private abbrev Waits (state : Async.Configuration n Label SortName) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

/-- An infinite sequence of prioritized rounds gives one FIFO execution
with the complete, unchanged paths of all participants. It retains
delivery of queued messages from the original live execution. -/
theorem CharacteristicPrefix.exists_infinite_execution {hole : Fin n} {tester : L} {run : Exec}
    (prefixes : Nat → CharacteristicPrefix hole tester run)
    (progress : ∀ i, ∃ action, (prefixes i).Extends (prefixes (i + 1)) action ∧
      ((prefixes i).HoleEnabled → (prefixes i).holeTrace.length < (prefixes (i + 1)).holeTrace.length))
    (unique : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (live : run.Live Async.Configuration.queues Waits) :
    ∃ ordered : Exec, ordered.states 0 = run.states 0 ∧
      (∀ time, ∃ event, ordered.events time = some event) ∧
      (∀ i, ordered.traceBefore (prefixes i).cut = (prefixes i).ordered.traceBefore (prefixes i).cut ∧
        ∀ time ≤ (prefixes i).cut, ordered.states time = (prefixes i).ordered.states time) ∧
      (∀ role, Async.endpointPath ordered role 0 = Async.endpointPath run role 0) ∧
      ordered.Drains Async.Configuration.queues := by
  have grows i : (prefixes i).cut < (prefixes (i + 1)).cut := by
    obtain ⟨_, extension, _⟩ := progress i
    exact extension.grows
  have traces i : (prefixes i).ordered.traceBefore (prefixes i).cut <+:
      (prefixes (i + 1)).ordered.traceBefore (prefixes (i + 1)).cut := by
    obtain ⟨_, extension, _⟩ := progress i
    exact extension.trace_prefix
  have valid i time role : Local.Unambiguous (((prefixes i).ordered.states time).endpoints role) :=
    Async.Configuration.unambiguous_after_run ((prefixes i).ordered.traceBefore_runs time)
      role ((prefixes i).starts.symm ▸ unique role)
  obtain ⟨ordered, begins, fires, agrees⟩ := Cfsm.Execution.exists_of_growing_prefixes
    (fun i => (prefixes i).ordered) (fun i => (prefixes i).cut) (fun i => (prefixes i).starts)
    (fun i => (prefixes i).slots) grows traces
    (valid := fun (state : Async.Configuration n Label SortName) => ∀ role, Local.Unambiguous (state.endpoints role))
    valid (fun {event before _ _} unambiguous first last =>
      Async.Configuration.step_unique_of (event := event) (source := before)
        (fun left right => (unambiguous event.subject).step_unique left right) first last)
  have enough (i : Nat) : i ≤ (prefixes i).cut := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (grows i))
  have originalCovered (role : Fin n) (time : Nat) :
      ∃ later, Async.endpointTrace role (run.traceBefore time) <+:
        Async.endpointTrace role (ordered.traceBefore later) := by
    by_cases here : role = hole
    · subst role
      obtain ⟨i, shows⟩ := CharacteristicPrefix.hole_trace_cofinal prefixes progress (unique hole) live time
      exact ⟨(prefixes i).cut, (agrees i).1.symm ▸ shows⟩
    · have shows := CharacteristicPrefix.peer_trace_cofinal prefixes
        (fun i => by obtain ⟨action, extension, _⟩ := progress i; exact ⟨action, extension⟩) time role here
      exact ⟨(prefixes time).cut, (agrees time).1.symm ▸ shows⟩
  have orderedCovered (role : Fin n) (time : Nat) :
      ∃ later, Async.endpointTrace role (ordered.traceBefore time) <+:
        Async.endpointTrace role (run.traceBefore later) := by
    obtain ⟨align, same, suffix⟩ := (prefixes time).reschedules
    let later := max align (prefixes time).cut
    refine ⟨later, ?_⟩
    have preserves := (Async.Reschedules.after same suffix (Nat.le_max_left align (prefixes time).cut)).1 role
    have before : Async.endpointTrace role (ordered.traceBefore time) <+:
        Async.endpointTrace role (ordered.traceBefore (prefixes time).cut) :=
      (ordered.traceBefore_prefix (enough time)).filterMap _
    have originalPrefix : Async.endpointTrace role ((prefixes time).ordered.traceBefore (prefixes time).cut) <+:
        Async.endpointTrace role ((prefixes time).ordered.traceBefore later) :=
      ((prefixes time).ordered.traceBefore_prefix (Nat.le_max_right align (prefixes time).cut)).filterMap _
    rw [(agrees time).1] at before
    rw [preserves] at originalPrefix
    exact before.trans originalPrefix
  have paths role : Async.endpointPath ordered role 0 = Async.endpointPath run role 0 := by
    have forward := Async.endpointPath_extends_of_cofinal_traces (originalCovered role)
    have backward := Async.endpointPath_extends_of_cofinal_traces (orderedCovered role)
    apply Local.Async.Path.ext
    funext index
    cases recorded : (Async.endpointPath ordered role 0).atIndex index with
    | none =>
      cases reference : (Async.endpointPath run role 0).atIndex index with
      | none => rfl
      | some action => cases recorded.symm.trans (forward index action reference)
    | some action => exact (backward index action recorded).symm
  refine ⟨ordered, begins, fires, agrees, paths, ?_⟩
  apply Async.drains_of_aligned_paths (hole := hole) live.1 (congrArg Async.Configuration.queues begins)
  · rw [paths hole]
    exact Local.Async.Refines.refl _
  · exact fun role _ => paths role

end Mpst.Scoped.Global
