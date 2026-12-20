import Mpst.CrashStop.Async.HeadSafety
import Mpst.CrashStop.Async.Transfer

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]
  {R : Fin n → Prop} {f : Failed n} {g : Runtime n Label SortName 0}
  {s : Config n Label SortName} {r : Fin n} {a : Local n Label SortName}

theorem Associated.active (ok : Associated f g s) (on : s.endpoint r = some a) :
    f r = false := by
  cases live : f r with
  | false => rfl
  | true => rw [(ok.stopped r).mpr live] at on; cases on

theorem Associated.headSafe (ok : Associated f g s) (shape : Shape R f false g)
    (valid : Valid g) (on : s.endpoint r = some a) : HeadSafe f s.queue r a := by
  have live := ok.active on
  obtain ⟨_, _, eq, pr, sub⟩ := ok.implements live
  cases Option.some.inj (on.symm.trans eq)
  have safe := (candidate_of_project pr).safe shape valid live ok.queues
  constructor
  · intro peer args b out
    obtain ⟨_, act, _⟩ := sub.send out
    exact safe.output act
  · rintro c k args dst ⟨_, _, _, inp⟩ head
    obtain ⟨_, accept⟩ := safe.input dst (sub.ready inp) head
    obtain ⟨_, act, _⟩ := sub.input accept
    exact ⟨_, act⟩

/-- A runtime witness for an implementation, allowing endpoint refinement. -/
def Realized (R : Fin n → Prop) (s : Config n Label SortName) :=
  ∃ f g, Shape R f false g ∧ Valid g ∧ Associated f g s

theorem realized_safety : SafetyProperty R (Realized (Label := Label) (SortName := SortName) R) := by
  constructor
  · rintro s c ⟨l, args⟩ rest ⟨_, _, shape, valid, ok⟩ ⟨_, _, _, _, on, inp⟩ head
    obtain ⟨_, accept⟩ := (ok.headSafe shape valid on).input (c := c) rfl
      ⟨_, _, _, inp⟩ (.data head)
    exact ⟨_, .recv on head accept⟩
  · rintro s c ⟨_, _, shape, valid, ok⟩ ⟨_, _, _, _, on, inp⟩ dead empty
    obtain ⟨_, accept⟩ := (ok.headSafe shape valid on).input (c := c) rfl
      ⟨_, _, _, inp⟩ (.signal ((ok.stopped _).mp dead) empty)
    exact ⟨_, .detect dead on empty accept⟩
  · rintro s i body ⟨f, g, shape, valid, x, ex, sub⟩ mu
    obtain ⟨_, eq, rel⟩ := sub.live mu
    refine ⟨f, g, shape, valid, x, ex, ?_, sub.queues⟩
    intro j
    by_cases same : j = i
    · simp [Config.advance, replaceAt, same, eq]
      exact .unfold rel
    · simpa [Config.advance, replaceAt, same] using sub.endpoints j
  · rintro s e t ⟨_, _, shape, valid, ok⟩ step
    obtain ⟨_, ⟨move, _⟩, next⟩ := (operational_correspondence shape valid ok).forward step
    exact ⟨_, _, shape.step move, valid.step move, next⟩

theorem Realized.safe (ok : Realized R s) : Safe R s := ⟨_, realized_safety, ok⟩

theorem Realized.outputs (ok : Realized R s) : Always R DataOutputs s := by
  intro trace t run i a peer args b on
  obtain ⟨_, _, shape, valid, next⟩ := realized_safety.after_run ok run
  exact (next.headSafe shape valid on).output

theorem Checked.realized {reliable : Fin n → Bool} {source : Global n Label SortName 0}
    (ok : Checked reliable source) : Realized (fun i => reliable i) (initialConfig reliable source) :=
  ⟨_, _, initial_shape ok.handlers, valid_initial.mpr ⟨ok.guarded, ok.distinct⟩, ok.exact.associated⟩

end Mpst.CrashStop.Async.Protocol.Committed
