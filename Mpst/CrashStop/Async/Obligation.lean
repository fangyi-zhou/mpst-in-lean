import Mpst.CrashStop.Async.ProjectionProgress

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {f : Failed n} {R : Fin n → Prop}

def rootActor (p : Scoped.Async.Phase (Fin n)) : Fin n :=
  match p with
  | .ready d => d.sender
  | .pending d _ => d.receiver

def Root (g : Runtime n Label SortName 0) (r : Fin n) :=
  match g with
  | .branch p _ _ _ _ => r = rootActor p
  | _ => False

def inputEvent (c : Scoped.Channel (Fin n)) (args : List SortName) :
    Option Label → Action n Label SortName
  | some label => .recv (channel c) (label, args)
  | none => .detect (channel c)

/-- A finite bound on the prefixes preceding an event satisfying P.
    Ready interactions cost two steps and committed ones cost one.
    A loop costs one unit to expose, even though unfolding is silent. -/
inductive Bound (f : Failed n) (P : Action n Label SortName → Prop) :
    Nat → Runtime n Label SortName 0 → Prop where
  | send {c : Scoped.Channel (Fin n)} : (∀ m, P (.send (channel c) m)) →
      Bound f P k (.branch (.ready c) l args g gs)
  | await {c : Scoped.Channel (Fin n)} : f c.receiver = false →
      (∀ e, subject e = c.receiver → P e) →
      Bound f P (k+1) (.branch (.ready c) l args g gs)
  | input {c : Scoped.Channel (Fin n)} :
      At a sorts u j (.cons l args g gs) → P (inputEvent c sorts a) →
      Bound f P k (.branch (.pending c j) l args g gs)
  | receiver {c : Scoped.Channel (Fin n)} : (∀ e, subject e = c.receiver → P e) →
      Bound f P k (.branch (.pending c j) l args g gs)
  | ready : (∀ ⦃a sorts u i⦄, At a sorts u i (.cons l args g gs) → Bound f P k u) →
      Bound f P (k+2) (.branch (.ready c) l args g gs)
  | pending : At a sorts u j (.cons l args g gs) → Bound f P k u →
      Bound f P (k+1) (.branch (.pending c j) l args g gs)
  | loop : Bound f P k body.unfold → Bound f P (k+1) (.mu body)

variable {c : Scoped.Channel (Fin n)} {r : Fin n} {j k : Nat} {l : Option Label} {args : List SortName}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {e : Action n Label SortName} {P : Action n Label SortName → Prop}
  {s : Config n Label SortName}

theorem Bound.weaken (b : Bound f P k g) {m} (le : k ≤ m) : Bound f P m g := by
  induction b generalizing m with
  | send hit => exact .send hit
  | receiver hit => exact .receiver hit
  | input pos hit => exact .input pos hit
  | await live hit => cases m with
    | zero => omega
    | succ => exact .await live hit
  | ready _ ih =>
    match m with
    | 0 | 1 => omega
    | m+2 => exact .ready (fun _ _ _ _ pos => ih pos (by omega))
  | pending pos _ ih =>
    cases m with
    | zero => omega
    | succ => exact .pending pos (ih (by omega))
  | loop _ ih =>
    cases m with
    | zero => omega
    | succ => exact .loop (ih (by omega))

theorem bound_menu {gs : Menu n Label SortName 0} (all : ∀ ⦃a sorts u i⦄, At a sorts u i gs → ∃ k, Bound f P k u) :
    ∃ k, ∀ ⦃a sorts u i⦄, At a sorts u i gs → Bound f P k u := by
  cases gs with
  | nil => exact ⟨0, by intros; contradiction⟩
  | cons _ _ _ rest =>
    obtain ⟨a, head⟩ := all .here
    obtain ⟨b, tail⟩ := bound_menu (gs := rest) (fun _ _ _ _ pos => all (.there pos))
    refine ⟨max a b, ?_⟩
    intro l args u i pos
    cases pos with
    | here => exact head.weaken (Nat.le_max_left ..)
    | there rest => exact (tail rest).weaken (Nat.le_max_right ..)

private theorem previous (step : All .selectedOnly R f e gs hs)
    (pos : At l args h j hs) : ∃ g, At l args g j gs ∧ Move .selectedOnly R f e g h := by
  induction pos generalizing gs with
  | here => cases step with | cons move => exact ⟨_, .here, move⟩
  | there _ ih =>
    cases step with
    | cons _ tail =>
      obtain ⟨_, atIndex, move⟩ := ih tail
      exact ⟨_, .there atIndex, move⟩

private theorem updated (step : One .selectedOnly R f e j gs hs)
    (pos : At l args g j gs) : ∃ h, At l args h j hs ∧ Move .selectedOnly R f e g h := by
  induction pos generalizing hs with
  | here => cases step with | here move => exact ⟨_, .here, move⟩
  | there _ ih =>
    cases step with
    | there tail =>
      obtain ⟨_, atIndex, move⟩ := ih tail
      exact ⟨_, .there atIndex, move⟩

def Advance (f : Failed n) (P : Action n Label SortName → Prop) (k : Nat)
    (g : Runtime n Label SortName 0) (e : Action n Label SortName) (h : Runtime n Label SortName 0) :=
  Bound f P k h ∧ ((∀ r, Root g r → subject e ≠ r ∧ Root h r) ∨ ∃ m < k, Bound f P m h)

private theorem decrease {m} (lt : m < k) (b : Bound f P m h) : Advance f P k g e h :=
  ⟨b.weaken (Nat.le_of_lt lt), .inr ⟨m, lt, b⟩⟩

theorem Bound.advance (b : Bound f P k g) (ord : Ordinary e) (miss : ¬ P e)
    (step : Move .selectedOnly R f e g h) : Advance f P k g e h := by
  induction b generalizing h with
  | send hit =>
    cases step with
    | send | loss => exact (miss (hit _)).elim
    | ready other => exact ⟨.send hit, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
    | crash => exact (ord _ rfl).elim
  | await live hit =>
    cases step with
    | send => exact decrease (Nat.lt_succ_self _) (.receiver hit)
    | loss dead => rw [dead] at live; cases live
    | ready other => exact ⟨.await live hit, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
    | crash => exact (ord _ rfl).elim
  | receiver hit =>
    cases step with
    | recv | detect => exact (miss (hit _ rfl)).elim
    | pending _ eq => cases eq
    | selected other => exact ⟨.receiver hit, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
    | crash => exact (ord _ rfl).elim
  | input pos hit =>
    cases step with
    | recv pick | detect _ pick =>
      obtain ⟨rfl, rfl, rfl⟩ := pos.unique pick
      exact (miss hit).elim
    | pending _ eq => cases eq
    | selected other _ update =>
      obtain ⟨_, atIndex, _⟩ := updated update pos
      exact ⟨.input atIndex hit, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
    | crash => exact (ord _ rfl).elim
  | ready all ih =>
    cases step with
    | send _ pos => exact decrease (Nat.lt_succ_self _) (.pending pos (all pos))
    | loss _ pos => exact decrease (by omega) (all pos)
    | ready other _ moves =>
      refine ⟨.ready ?_, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
      intro a sorts u i pos
      obtain ⟨_, prev, move⟩ := previous moves pos
      exact (ih prev move).1
    | crash => exact (ord _ rfl).elim
  | pending pos b ih =>
    cases step with
    | recv pick | detect _ pick =>
      cases (pos.unique pick).2.2
      exact decrease (Nat.lt_succ_self _) b
    | pending _ eq => cases eq
    | selected other _ update =>
      obtain ⟨_, atIndex, move⟩ := updated update pos
      exact ⟨.pending atIndex (ih move).1, .inl (by rintro _ rfl; exact ⟨other, rfl⟩)⟩
    | crash => exact (ord _ rfl).elim
  | loop _ ih =>
    cases step with
    | unfold move => exact decrease (Nat.lt_succ_self _) (ih move).1
    | crash => exact (ord _ rfl).elim

end Mpst.CrashStop.Async.Protocol.Committed
