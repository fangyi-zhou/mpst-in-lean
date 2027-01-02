import Mpst.CrashStop.Async.Correspondence.InputDiamond
import Mpst.CrashStop.Async.Safety.HeadProgress

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {c : Scoped.Channel (Fin n)} {e : Action n Label SortName}
  {s t u v : Config n Label SortName} {j : Nat} {l k : Option Label} {sorts args : List SortName}
  {first next g h : Runtime n Label SortName 0} {rest tail : Menu n Label SortName 0}

local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts first rest
local notation "Q" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts next tail

theorem untouched_endpoint (step : Step R e s t) (ordinary : Ordinary e) {r} (ne : subject e ≠ r) :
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

/-- A blocked implementation can keep its old input menu when the
    projected type changes, for example through unfolding. -/
def Retains (r : Fin n) (g h : Runtime n Label SortName 0) : Prop :=
  ∀ a, project r g = some a →
    ∃ b, project r h = some b ∧ (a = b ∨ Scoped.Local.SyncSubtype a b)

theorem Retains.of_eq {r : Fin n} (eq : project r g = project r h) : Retains r g h :=
  fun a before => ⟨a, eq.symm.trans before, .inl rfl⟩

/-- Restore the blocked receiver. All other exact endpoints come from
    the continuation reached in the opposite order. -/
private theorem reassemble (ok : Associated f P s)
    (pos : Scoped.Async.At k args h j (.cons l sorts next tail))
    (stable : Retains c.receiver P Q)
    (blocked : t.endpoint c.receiver = s.endpoint c.receiver)
    (others : ∀ i, i ≠ c.receiver → t.endpoint i = v.endpoint i)
    (avail : Available t) (aligned : SelectedQueues f t.queue Q)
    (child : Associated f h v) : Associated f Q t := by
  obtain ⟨x, ex, sx⟩ := ok
  obtain ⟨z, ez, vz⟩ := child
  have live := ex.receiver_live
  obtain ⟨a, atX⟩ : ∃ a, x.endpoint c.receiver = some a := by
    cases eq : x.endpoint c.receiver with
    | none => rw [(ex.stopped _).mp eq] at live; cases live
    | some a => exact ⟨_, rfl⟩
  have old := (ex.projection _ live).trans atX
  obtain ⟨b, newView, le⟩ := stable a old
  obtain ⟨w, actual, sub⟩ := sx.actual atX
  have widened : Below w b := by
    rcases le with rfl | le
    · exact sub
    · exact widen_projection sub (project_unambiguous old) le
  let y : Config n Label SortName :=
    ⟨replaceAt z.endpoint c.receiver (some b), t.queue⟩
  have related : Refines t y := by
    refine ⟨?_, rfl⟩
    intro i
    by_cases eq : i = c.receiver
    · subst i; simp only [y, replaceAt, ↓reduceIte, blocked, actual]; exact .some widened
    · simpa [y, replaceAt, eq, others i eq] using vz.endpoints i
  refine ⟨y, ⟨?_, ?_, ?_, aligned⟩, related⟩
  · intro i
    by_cases eq : i = c.receiver
    · subst i; simp [y, replaceAt, live]
    · simpa [y, replaceAt, eq] using ez.stopped i
  · intro i live
    by_cases eq : i = c.receiver
    · subst i; simp [y, replaceAt, newView]
    · simpa [y, replaceAt, eq, pending_eq eq pos] using ez.projection _ live
  · intro d
    exact (avail d).trans ⟨related.dead, related.stopped⟩

/-- Forward simulation for one label, uniformly over endpoint refinements. -/
def Forward (R : Fin n → Prop) (f : Failed n) (e : Action n Label SortName)
    (g : Runtime n Label SortName 0) : Prop :=
  ∀ ⦃s t⦄, Associated f g s → Step R e s t →
    ∃ h, Reduces R f e g h ∧ Associated f h t

theorem Forward.unfold {body : Runtime n Label SortName 1} (ordinary : Ordinary e)
    (opens : Opens f body) (inner : Forward R f e (Scoped.Term.unfold body)) :
    Forward R f e (.mu body) := by
  intro s t ok step
  obtain ⟨_, move, after⟩ := inner (ok.unfold opens) step
  cases move with
  | failure => exact (ordinary _ rfl).elim
  | action _ live act => exact ⟨_, .action ordinary live (.unfold act), after⟩

/-- Commute the input to the front, use correspondence in the selected
    continuation and restore the pending prefix. No condition is imposed
    on moves in discarded branches. -/
theorem pending_forward (ordinary : Ordinary e)
    (marked : Marked f c j (.cons l sorts first rest)) (plain : Plain c.receiver P)
    (stable : subject e ≠ c.receiver → ∀ q, Reduces R f e P q →
      Retains c.receiver P q)
    (child : subject e ≠ c.receiver → ∀ k args g,
      Scoped.Async.At k args g j (.cons l sorts first rest) → Forward R f e g) :
    Forward R f e P := by
  intro s t ok step
  obtain ⟨a, g, u, matched, normal, actor⟩ := receiver_correspondence R ok marked plain
  by_cases same : subject e = c.receiver
  · obtain ⟨rfl, rfl⟩ := matched.localOnly step ordinary same
    exact ⟨_, matched.globalStep, matched.residual⟩
  have blocked := untouched_endpoint step ordinary same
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
        exact (untouched_endpoint last (by intro r eq; cases eq) (Ne.symm ne)).symm
      · cases last with | recv _ head _ => exact .data index head after.queues
    | detect _ pos =>
      obtain ⟨v, inner, last⟩ := detection_diamond read step ordinary same
      obtain ⟨_, reduction, after⟩ := child same _ _ _ pos before inner
      obtain ⟨_, _, lifted, index⟩ := lift_pending (c := c) pos ordinary same reduction
      refine ⟨_, lifted, reassemble ok index (stable same _ lifted) blocked ?_ avail ?_ after⟩
      · intro i ne
        exact (untouched_endpoint last (by intro r eq; cases eq) (Ne.symm ne)).symm
      · cases last with | detect _ _ empty _ => exact .detect index empty after.queues

end Mpst.CrashStop.Async.Protocol.Committed
