import Mpst.Process.Sync.Semantics

namespace Mpst.CrashStop.Sync

open Process

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type} {A M : Type}

/-- A single session. No label is reserved in the classical embedding. -/
structure Policy (n : Nat) (Label : Type) where
  reliable : Fin n → Prop
  recovery : Option Label

/-- A stopped participant is absent. Normal termination retains a live endpoint. -/
abbrev Network (n : Nat) (A : Type) := Fin n → Option A

def put (s : Network n A) (r : Fin n) (a : Option A) : Network n A :=
  fun i => if i = r then a else s i

inductive Event (n : Nat) (M : Type) where
  | transmit (channel : Cfsm.Channel n) (message : M)
  | crash (role : Fin n)
  /-- The channel runs from the stopped peer to the detecting receiver. -/
  | detect (channel : Cfsm.Channel n)

/-- CONCUR 2022, Definition 7. Loss is indistinguishable from delivery to the sender. -/
inductive Reduction (policy : Policy n Label) (view : M → Label × List SortName)
    (finished : A → Prop) (move : Direction → Fin n → M → A → A → Prop) :
    Event n M → Network n A → Network n A → Prop where
  | deliver {c : Cfsm.Channel n} {s m a b a' b'} :
      policy.recovery ≠ some (view m).1 →
      s c.sender = some a → s c.receiver = some b →
      move .send c.receiver m a a' → move .receive c.sender m b b' →
      Reduction policy view finished move (.transmit c m) s
        (put (put s c.sender (some a')) c.receiver (some b'))
  | loss {c : Cfsm.Channel n} {s m a a'} :
      policy.recovery ≠ some (view m).1 →
      s c.sender = some a → s c.receiver = none → move .send c.receiver m a a' →
      Reduction policy view finished move (.transmit c m) s (put s c.sender (some a'))
  | crash {r s a} : ¬ policy.reliable r → s r = some a → ¬ finished a →
      Reduction policy view finished move (.crash r) s (put s r none)
  | detect {c : Cfsm.Channel n} {s m b b'} :
      policy.recovery = some (view m).1 → (view m).2 = [] →
      s c.sender = none → s c.receiver = some b → move .receive c.sender m b b' →
      Reduction policy view finished move (.detect c) s (put s c.receiver (some b'))

theorem Reduction.permanent {p : Policy n Label} {view : M → Label × List SortName}
    {finished : A → Prop} {move : Direction → Fin n → M → A → A → Prop}
    {e s t r} (h : Reduction p view finished move e s t) (stopped : s r = none) :
    t r = none := by
  cases h <;> simp only [put] <;> grind

abbrev Programs (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) :=
  Network n (Proc (Fin n) Label Value 0)

abbrev Types (n : Nat) (Label SortName : Type) :=
  Network n (Scoped.Local (Fin n) Label SortName 0)

abbrev step (p : Policy n Label) :
    Event n (Message Label Value) → Programs n Label Value → Programs n Label Value → Prop :=
  Reduction p Message.erase Terminates (fun d r m => Process.Step r m d)

abbrev typeStep (p : Policy n Label) :
    Event n (Label × List SortName) → Types n Label SortName → Types n Label SortName → Prop :=
  Reduction p id (fun t => Scoped.Local.Exposes t .end)
    (fun d r m => Scoped.Local.Step d r m.1 m.2)

def erase : Event n (Message Label Value) → Event n (Label × List SortName)
  | .transmit c m => .transmit c m.erase
  | .crash r => .crash r
  | .detect c => .detect c

end Mpst.CrashStop.Sync
