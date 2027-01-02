import Mpst.CrashStop.Async.Safety.ProjectionProgress

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {s t : Config n Label SortName}
  {R : Fin n → Prop} {e : Action n Label SortName}

private def Normal (s : Config n Label SortName) :=
  ∀ ⦃r a⦄, s.endpoint r = some a → a.NoEndBinder

private theorem Normal.advance (h : Normal s) {r a b dir peer k args}
    (on : s.endpoint r = some a) (move : Scoped.Local.Step dir peer k args a b) :
    Normal (s.advance r b) := by
  intro i u eq
  by_cases same : i = r
  · simp [Config.advance, replaceAt, same] at eq
    exact eq ▸ (h on).step move
  · exact h (by simpa [Config.advance, replaceAt, same] using eq)

private theorem Normal.step (h : Normal s) (move : Step R e s t) : Normal t := by
  cases move with
  | send on act | recv on _ act | detect _ on _ act => exact h.advance on act
  | @crash _ r =>
    intro i a eq
    by_cases same : i = r
    · simp [Config.fail, replaceAt, same] at eq
    · exact h (by simpa [Config.fail, replaceAt, same] using eq)

variable [DecidableEq Label] [DecidableEq SortName] {reliable : Fin n → Bool}
  {source : Global n Label SortName 0}

private theorem initial_normal : Normal (initialConfig reliable source) := by
  intro r a on
  change Protocol.project reliable r source = some a at on
  unfold Protocol.project at on
  split at on
  · obtain ⟨v, _, pr⟩ := Option.bind_eq_some_iff.mp on
    split at pr
    · rename_i b plain
      split at pr
      · cases pr; exact Scoped.Global.projectRecursive_noEndBinder plain
      · cases pr
    · unfold Scoped.Global.projectFull at pr
      split at pr
      · cases pr
      · split at pr
        · cases pr
        · cases pr; exact Scoped.Local.Graph.reify_noEndBinder _ _
  · cases on

theorem initial_canonical : Always R CanonicalEnds (initialConfig reliable source) := by
  intro trace t run i a on exp
  suffices h : Normal t from (h on).ended exp
  have h : Normal (initialConfig reliable source) := initial_normal
  generalize initialConfig reliable source = s at h run
  clear on exp
  induction run with
  | empty => exact h
  | cons step _ ih => exact ih (h.step step)

theorem Checked.deadlockFree (ok : Checked reliable source) :
    DeadlockFree (fun i => reliable i) (initialConfig reliable source) :=
  ok.realized.deadlockFree initial_canonical

end Mpst.CrashStop.Async.Protocol.Committed
