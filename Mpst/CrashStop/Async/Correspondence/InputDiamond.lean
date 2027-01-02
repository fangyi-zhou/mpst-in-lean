import Mpst.CrashStop.Async.Core.CommittedStep

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t u : Config n Label SortName} {e : Action n Label SortName}
  {c : Cfsm.Channel n} {m : Message Label SortName}

private theorem swap {I A : Type} [DecidableEq I] {i j : I} (ne : i ≠ j)
    (f : I → A) (a b : A) :
    replaceAt (replaceAt f i a) j b = replaceAt (replaceAt f j b) i a := by
  funext k
  simp [replaceAt]
  split <;> split <;> grind

private theorem retarget (step : Step R e s t) (eq : t = u) : Step R e s u := eq ▸ step

/-- The head can be read before or after another participant acts.
    A concurrent append to this very channel leaves the old head intact. -/
theorem delivery_diamond (read : Step R (.recv c m) s u)
    (step : Step R e s t) (ordinary : Ordinary e) (other : subject e ≠ c.receiver) :
    ∃ v, Step R e u v ∧ Step R (.recv c m) t v := by
  cases read with
  | @recv _ _ a b rest _ live queue input =>
    cases step with
    | crash => exact (ordinary _ rfl).elim
    | @send _ d _ z msg sender output =>
      change d.sender ≠ c.receiver at other
      refine ⟨_, .send (by simpa [Config.write, Config.advance, replaceAt, other] using sender) output, ?_⟩
      have same : ((s.advance d.sender z).write d ((s.queue d).map (· ++ [msg]))).endpoint c.receiver =
          some a := by simp [Config.write, Config.advance, replaceAt, other.symm, live]
      by_cases eq : d = c
      · subst d
        have move := Step.recv (R := R) (m := m) (rest := rest ++ [msg]) same
          (by simp [Config.write, Config.advance, replaceAt, queue]) input
        apply retarget move
        simp [Config.advance, Config.write, swap other s.endpoint]
        funext i
        by_cases h : i = c <;> simp [replaceAt, h]
      · have move := Step.recv (R := R) (m := m) (rest := rest) same
          (by simp [Config.write, Config.advance, replaceAt, Ne.symm eq, queue]) input
        apply retarget move
        simp [Config.advance, Config.write, swap other s.endpoint, swap eq s.queue]
        simp [replaceAt, eq]
    | @recv _ d _ z tail msg actor head pick =>
      change d.receiver ≠ c.receiver at other
      have ne : d ≠ c := by intro eq; subst d; contradiction
      refine ⟨_, .recv (by simpa [Config.write, Config.advance, replaceAt, other] using actor)
        (rest := tail) (by simpa [Config.write, Config.advance, replaceAt, ne] using head) pick, ?_⟩
      have move := Step.recv (R := R) (c := c) (m := m) (rest := rest)
        (s := (s.advance d.receiver z).write d (some tail))
        (by simp [Config.write, Config.advance, replaceAt, other.symm, live])
        (by simp [Config.write, Config.advance, replaceAt, ne.symm, queue]) input
      apply retarget move
      simp [Config.write, Config.advance, swap other s.endpoint, swap ne s.queue]
    | @detect _ d _ z dead actor empty pick =>
      change d.receiver ≠ c.receiver at other
      have ne : d ≠ c := by intro eq; subst d; contradiction
      have diff : d.sender ≠ c.receiver := by intro eq; rw [eq, live] at dead; cases dead
      refine ⟨_, .detect (by simpa [Config.write, Config.advance, replaceAt, diff] using dead)
        (by simpa [Config.write, Config.advance, replaceAt, other] using actor)
        (by simpa [Config.write, Config.advance, replaceAt, ne] using empty) pick, ?_⟩
      have move := Step.recv (R := R) (c := c) (m := m) (rest := rest)
        (s := s.advance d.receiver z) (by simp [Config.advance, replaceAt, other.symm, live]) queue input
      apply retarget move
      simp [Config.write, Config.advance, swap other s.endpoint]

/-- A successful detection has a dead sender, ruling out a concurrent
    append to the FIFO whose emptiness it observes. -/
theorem detection_diamond (read : Step R (.detect c) s u)
    (step : Step R e s t) (ordinary : Ordinary e) (other : subject e ≠ c.receiver) :
    ∃ v, Step R e u v ∧ Step R (.detect c) t v := by
  cases read with
  | @detect _ _ a b dead live empty input =>
    have finish {x : Config n Label SortName} (off : x.endpoint c.sender = none)
        (on : x.endpoint c.receiver = some a) (nil : x.queue c = some []) :
        Step R (.detect c) x (x.advance c.receiver b) := .detect off on nil input
    cases step with
    | crash => exact (ordinary _ rfl).elim
    | @send _ d _ z msg sender output =>
      change d.sender ≠ c.receiver at other
      have diff : c.sender ≠ d.sender := by intro eq; rw [eq, sender] at dead; cases dead
      have ne : c ≠ d := by intro eq; subst d; contradiction
      refine ⟨_, .send (by simpa [Config.advance, replaceAt, other] using sender) output, ?_⟩
      apply retarget (finish _ _ _)
      all_goals simp [Config.write, Config.advance, swap other s.endpoint, dead, live, empty,
        replaceAt, diff, ne, other.symm] <;> grind
    | @recv _ d _ z tail msg actor head pick =>
      change d.receiver ≠ c.receiver at other
      have diff : c.sender ≠ d.receiver := by intro eq; rw [eq, actor] at dead; cases dead
      have ne : c ≠ d := by intro eq; subst d; contradiction
      refine ⟨_, .recv (by simpa [Config.advance, replaceAt, other] using actor) head pick, ?_⟩
      apply retarget (finish _ _ _)
      all_goals simp [Config.write, Config.advance, swap other s.endpoint, dead, live, empty,
        replaceAt, diff, ne, other.symm] <;> grind
    | @detect _ d _ z off actor nil pick =>
      change d.receiver ≠ c.receiver at other
      have diff : c.sender ≠ d.receiver := by intro eq; rw [eq, actor] at dead; cases dead
      have back : d.sender ≠ c.receiver := by intro eq; rw [eq, live] at off; cases off
      refine ⟨_, .detect (by simpa [Config.advance, replaceAt, back] using off)
        (by simpa [Config.advance, replaceAt, other] using actor) nil pick, ?_⟩
      apply retarget (finish _ _ _)
      all_goals simp [Config.advance, swap other s.endpoint, dead, live, empty,
        replaceAt, diff, other.symm] <;> grind

end Mpst.CrashStop.Async.Protocol.Committed
