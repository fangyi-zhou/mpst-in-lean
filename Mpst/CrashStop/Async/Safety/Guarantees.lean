import Mpst.CrashStop.Async.Projection.CanonicalEnds
import Mpst.CrashStop.Async.Liveness.FairDrain
import Mpst.CrashStop.Async.Liveness.FairResponse

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]
  {R : Fin n → Prop} {s : Config n Label SortName}
  {reliable : Fin n → Bool} {source : Global n Label SortName 0}

/-- Any finite prefix may contain crashes. The fair suffix is crash-free. -/
theorem Realized.live (ok : Realized R s) : Live R s := by
  refine ⟨ok.safe, ?_⟩
  intro trace t run p start fair
  have initial : Realized R (p.state 0) := start.symm ▸ realized_safety.after_run ok run
  have inv := p.invariant realized_safety initial
  exact ⟨fun i _ _ _ head => (inv i).drain fair head,
    fun i _ wait => (inv i).respond fair wait⟩

theorem Checked.by_projection (ok : Checked reliable source) :
    let R := fun i => reliable i = true
    let x := initialConfig reliable source
    Safe R x ∧ DeadlockFree R x ∧ Live R x :=
  ⟨ok.realized.safe, ok.deadlockFree, ok.realized.live⟩

/-- The syntactic completion test needs canonical ends only for deadlock
    freedom. Safety and liveness apply to every refinement. -/
theorem Checked.refinement (ok : Checked reliable source)
    (sub : Refines s (initialConfig reliable source)) :
    let R := fun i => reliable i = true
    Safe R s ∧ Live R s ∧ (Always R CanonicalEnds s → DeadlockFree R s) := by
  obtain ⟨safe, free, live⟩ := ok.by_projection
  have valid : Always (fun i => reliable i) DataOutputs (initialConfig reliable source) :=
    ok.realized.outputs
  exact ⟨sub.safe safe, sub.live_transfer live valid, sub.deadlockFree free valid⟩

end Mpst.CrashStop.Async.Protocol.Committed
