import Mpst.CrashStop.Async.InputDiamond
import Mpst.CrashStop.Async.HeadProgress

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {c : Scoped.Channel (Fin n)} {e : Action n Label SortName}
  {s t u v : Config n Label SortName} {j : Nat} {l k : Option Label} {sorts args : List SortName}
  {first next g h : Runtime n Label SortName 0} {rest tail : Menu n Label SortName 0}

local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts first rest
local notation "Q" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts next tail

private theorem untouched (step : Step R e s t) (ordinary : Ordinary e) {r} (ne : subject e ≠ r) :
    t.endpoint r = s.endpoint r := by
  cases step with
  | crash => exact (ordinary _ rfl).elim
  | _ => simp only [subject] at ne; simp [Config.advance, Config.write, replaceAt, Ne.symm ne]

variable [DecidableEq Label] [DecidableEq SortName]

theorem Associated.available (ok : Associated f g s) : Available s := by
  obtain ⟨x, ex, sub⟩ := ok
  intro d
  rw [sub.queues, ex.available]
  exact ⟨sub.stopped, sub.dead⟩

theorem Associated.queues (ok : Associated f g s) : SelectedQueues f s.queue g := by
  obtain ⟨_, ex, sub⟩ := ok
  rw [sub.queues]
  exact ex.aligned

/-- Keep the blocked receiver's old exact endpoint. All other exact
    endpoints come from the continuation reached in the opposite order. -/
private theorem reassemble (ok : Associated f P s)
    (pos : Scoped.Async.At k args h j (.cons l sorts next tail))
    (stable : project c.receiver P = project c.receiver Q)
    (blocked : t.endpoint c.receiver = s.endpoint c.receiver)
    (others : ∀ i, i ≠ c.receiver → t.endpoint i = v.endpoint i)
    (avail : Available t) (aligned : SelectedQueues f t.queue Q)
    (child : Associated f h v) : Associated f Q t := by
  obtain ⟨x, ex, sx⟩ := ok
  obtain ⟨z, ez, vz⟩ := child
  let y : Config n Label SortName :=
    ⟨replaceAt z.endpoint c.receiver (x.endpoint c.receiver), t.queue⟩
  have related : Refines t y := by
    refine ⟨?_, rfl⟩
    intro i
    by_cases eq : i = c.receiver
    · subst i; simpa [y, replaceAt, blocked] using sx.endpoints c.receiver
    · simpa [y, replaceAt, eq, others i eq] using vz.endpoints i
  refine ⟨y, ⟨?_, ?_, ?_, aligned⟩, related⟩
  · intro i
    by_cases eq : i = c.receiver
    · subst i; simpa [y, replaceAt] using ex.stopped c.receiver
    · simpa [y, replaceAt, eq] using ez.stopped i
  · intro i live
    by_cases eq : i = c.receiver
    · subst i; simpa [y, replaceAt, ← stable] using ex.projection _ live
    · simpa [y, replaceAt, eq, pending_eq eq pos] using ez.projection _ live
  · intro d
    exact (avail d).trans ⟨related.dead, related.stopped⟩

/-- Forward simulation for one label, uniformly over endpoint refinements. -/
def Forward (R : Fin n → Prop) (f : Failed n) (e : Action n Label SortName)
    (g : Runtime n Label SortName 0) : Prop :=
  ∀ ⦃s t⦄, Associated f g s → Step R e s t →
    ∃ h, Reduces R f e g h ∧ Associated f h t

/-- Commute the input to the front, use correspondence in the selected
    continuation and restore the pending prefix. No condition is imposed
    on moves in discarded branches. -/
theorem pending_forward (ordinary : Ordinary e)
    (marked : Marked f c j (.cons l sorts first rest)) (plain : Plain c.receiver P)
    (stable : subject e ≠ c.receiver → ∀ q, Reduces R f e P q →
      project c.receiver P = project c.receiver q)
    (child : subject e ≠ c.receiver → ∀ k args g,
      Scoped.Async.At k args g j (.cons l sorts first rest) → Forward R f e g) :
    Forward R f e P := by
  intro s t ok step
  obtain ⟨a, g, u, matched, normal, actor⟩ := receiver_correspondence R ok marked plain
  by_cases same : subject e = c.receiver
  · obtain ⟨rfl, rfl⟩ := matched.localOnly step ordinary same
    exact ⟨_, matched.globalStep, matched.residual⟩
  have blocked := untouched step ordinary same
  have avail := step.available ok.available
  have read := matched.localStep
  have before := matched.residual
  cases matched.globalStep with
  | failure => exact (normal _ rfl).elim
  | action _ _ move =>
    cases move with
    | crash => exact (normal _ rfl).elim
    | selected ne | pending ne => exact (ne actor).elim
    | recv pos =>
      obtain ⟨v, inner, last⟩ := delivery_diamond read step ordinary same
      obtain ⟨_, reduction, after⟩ := child same _ _ _ pos before inner
      obtain ⟨_, _, lifted, index⟩ := lift_pending (c := c) pos ordinary same reduction
      refine ⟨_, lifted, reassemble ok index (stable same _ lifted) blocked ?_ avail ?_ after⟩
      · intro i ne
        exact (untouched last (by intro r eq; cases eq) (Ne.symm ne)).symm
      · cases last with | recv _ head _ => exact .data index head after.queues
    | detect _ pos =>
      obtain ⟨v, inner, last⟩ := detection_diamond read step ordinary same
      obtain ⟨_, reduction, after⟩ := child same _ _ _ pos before inner
      obtain ⟨_, _, lifted, index⟩ := lift_pending (c := c) pos ordinary same reduction
      refine ⟨_, lifted, reassemble ok index (stable same _ lifted) blocked ?_ avail ?_ after⟩
      · intro i ne
        exact (untouched last (by intro r eq; cases eq) (Ne.symm ne)).symm
      · cases last with | detect _ _ empty _ => exact .detect index empty after.queues

end Mpst.CrashStop.Async.Protocol.Committed
