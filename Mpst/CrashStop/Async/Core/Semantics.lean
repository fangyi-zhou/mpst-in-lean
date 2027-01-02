import Mpst.Scoped.Async.Local
import Mpst.Process.Core.Head

namespace Mpst.CrashStop.Async

abbrev Message (Label SortName : Type) := Label × List SortName
/-- Only input menus can use the recovery tag (none) in the LTS. -/
abbrev Local (n : Nat) (Label SortName : Type) := Scoped.Local (Fin n) (Option Label) SortName 0
abbrev Queue (Label SortName : Type) := Option (List (Message Label SortName))

structure Config (n : Nat) (Label SortName : Type) where
  endpoint : Fin n → Option (Local n Label SortName)
  queue : Cfsm.Channel n → Queue Label SortName

inductive Action (n : Nat) (Label SortName : Type) where
  | send (c : Cfsm.Channel n) (m : Message Label SortName)
  | recv (c : Cfsm.Channel n) (m : Message Label SortName)
  | crash (r : Fin n)
  | detect (c : Cfsm.Channel n)

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t : Config n Label SortName} {c : Cfsm.Channel n} {r : Fin n}

def replaceAt {I A : Type} [DecidableEq I] (f : I → A) (i : I) (a : A) :=
  fun j => if j = i then a else f j

def Config.advance (s : Config n Label SortName) (r : Fin n) (a : Local n Label SortName) :=
  { s with endpoint := replaceAt s.endpoint r (some a) }

def Config.write (s : Config n Label SortName) (c : Cfsm.Channel n) (q : Queue Label SortName) :=
  { s with queue := replaceAt s.queue c q }

def Config.fail (s : Config n Label SortName) (r : Fin n) : Config n Label SortName :=
  ⟨replaceAt s.endpoint r none, fun d => if d.receiver = r then none else s.queue d⟩

/-- Figure 8, restricted to failures outside R. Unfolding is handled by Local.Step. -/
inductive Step (R : Fin n → Prop) :
    Action n Label SortName → Config n Label SortName → Config n Label SortName → Prop where
  | send {s : Config n Label SortName} {c : Cfsm.Channel n} {a b} {m : Message Label SortName} :
      s.endpoint c.sender = some a →
      Scoped.Local.Step .send c.receiver (some m.1) m.2 a b →
      Step R (.send c m) s ((s.advance c.sender b).write c
        ((s.queue c).map (· ++ [m])))
  | recv {s : Config n Label SortName} {c : Cfsm.Channel n} {a b rest} {m : Message Label SortName} :
      s.endpoint c.receiver = some a → s.queue c = some (m :: rest) →
      Scoped.Local.Step .receive c.sender (some m.1) m.2 a b →
      Step R (.recv c m) s ((s.advance c.receiver b).write c (some rest))
  | crash {s : Config n Label SortName} {r a} : ¬ R r → s.endpoint r = some a →
      ¬ Scoped.Local.Exposes a .end → Step R (.crash r) s (s.fail r)
  | detect {s : Config n Label SortName} {c : Cfsm.Channel n} {a b} :
      s.endpoint c.sender = none → s.endpoint c.receiver = some a →
      s.queue c = some [] → Scoped.Local.Step .receive c.sender none [] a b →
      Step R (.detect c) s (s.advance c.receiver b)

/-- Definition 10, A4(i), independently of global association. -/
def Available (s : Config n Label SortName) : Prop :=
  ∀ c, s.queue c = none ↔ s.endpoint c.receiver = none

theorem Step.available {e} (h : Step R e s t) (ok : Available s) : Available t := by
  intro d
  have hd := ok d
  cases h with
  | send live _ =>
    simp only [Config.write, Config.advance, replaceAt]
    split <;> simp_all <;> grind
  | recv live head _ =>
    simp only [Config.write, Config.advance, replaceAt]
    grind
  | crash =>
    simp only [Config.fail, replaceAt]
    grind
  | detect =>
    simp only [Config.advance, replaceAt]
    grind

theorem Step.stopped {e} (h : Step R e s t) (dead : s.endpoint r = none) :
    t.endpoint r = none := by
  cases h <;> simp only [Config.fail, Config.write, Config.advance, replaceAt] <;> grind

theorem Step.outgoing (h : Step R (.crash c.sender) s t) : t.queue c = s.queue c := by
  cases h
  simp [Config.fail, c.distinct.symm]

theorem Step.loss {m} (h : Step R (.send c m) s t) (off : s.queue c = none) :
    t.queue = s.queue := by
  cases h
  funext d
  by_cases eq : d = c <;> simp [Config.write, Config.advance, replaceAt, eq, off]

theorem Step.no_early_detection {m rest} (pending : s.queue c = some (m :: rest)) :
    ¬ Step R (.detect c) s t := by
  intro h
  cases h <;> grind

end Mpst.CrashStop.Async
