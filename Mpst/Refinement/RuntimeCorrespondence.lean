import Mpst.Refinement.RuntimeRelation
import Mpst.Refinement.RuntimePreservation

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k : Nat} {L : Type} {s t : State n L} {e f : Event n L}
  {d : Direction} {p : Fin n} {l : L} {a : Payload Nat} {x y : Endpoint n L}
  {u v : Network n L}

def Ordered : Endpoint n L → Prop
  | .atType (k := k) ctx _ => ctx.map Entry.name = List.range k

private theorem orderedAdvance {ctx : Ctx Nat} {mode ty} {next : Local n L (k+1) 0}
    (h : ctx.map Entry.name = List.range k) : Ordered (advance ctx mode ty next) := by
  simp [advance, Ordered, h, List.range_succ, stamp, Payload.entry]

theorem Move.ordered (st : Move d p l a x y) (h : Ordered x) : Ordered y := by
  induction st with
  | act => exact orderedAdvance h
  | skip _ _ ih | loop _ ih => exact ih (orderedAdvance h)

theorem Move.records (st : Move d p l a x y) :
    ∃ extra, y.context = x.context ++ extra ++ [a.entry .omega] := by
  induction st with
  | act => exact ⟨[], by simp [advance, Endpoint.context]⟩
  | skip _ _ ih | loop _ ih =>
    obtain ⟨extra, eq⟩ := ih
    simp only [advance, Endpoint.context] at eq ⊢
    rw [eq, List.append_assoc _ [_] extra]
    exact ⟨_, rfl⟩

theorem Result.sender (h : Result e.channel.sender e t x) :
    ∃ y, Offer x .send e.channel.receiver e y ∧ Related e.channel.sender t y := by
  cases h with
  | idle away _ => exact (away.1 rfl).elim
  | @acted d p y side offer next =>
    generalize eq : e.channel.sender = r at side next
    cases side with
    | send => exact ⟨_, offer, next⟩
    | recv => exact (e.channel.distinct eq).elim

theorem Result.receiver (h : Result e.channel.receiver e t x) :
    ∃ y, Offer x .receive e.channel.sender e y ∧ Related e.channel.receiver t y := by
  cases h with
  | idle away _ => exact (away.2 rfl).elim
  | @acted d p y side offer next =>
    generalize eq : e.channel.receiver = r at side next
    cases side with
    | recv => exact ⟨_, offer, next⟩
    | send => exact (e.channel.distinct eq.symm).elim

structure Associated (s : State n L) (u : Network n L) : Prop where
  sound : Sound s
  ordered : ∀ r, Ordered (u r)
  control : Silent.Associated s.control (fun r => (u r).control)
  symbolic : ∀ r, Related r s (u r)

theorem Associated.after (h : Associated s u) (st : Step e s t) (sync : Sync e u v) :
    Associated t v := by
  refine ⟨(st.change h.sound).sound, ?_, h.control.after st.control sync.control, ?_⟩
  · intro r
    by_cases hs : r = e.channel.sender
    · subst r; exact sync.send.ordered (h.ordered _)
    by_cases hr : r = e.channel.receiver
    · subst r; exact sync.recv.ordered (h.ordered _)
    rw [sync.idle r ⟨hs, hr⟩]; exact h.ordered _
  · intro r
    by_cases hs : r = e.channel.sender
    · subst r
      obtain ⟨_, offer, next⟩ := (st.effect (h.symbolic _)).sender
      rw [(offer.unique sync.send).2]; exact next
    by_cases hr : r = e.channel.receiver
    · subst r
      obtain ⟨_, offer, next⟩ := (st.effect (h.symbolic _)).receiver
      rw [(offer.unique sync.recv).2]; exact next
    rw [sync.idle r ⟨hs, hr⟩]
    exact (st.effect (h.symbolic _)).outside ⟨hs, hr⟩

theorem Associated.forward (h : Associated s u) (st : Step e s t) :
    ∃ v, Sync e u v ∧ Associated t v := by
  obtain ⟨x, a, _⟩ := (st.effect (h.symbolic _)).sender
  obtain ⟨y, b, _⟩ := (st.effect (h.symbolic _)).receiver
  let v := fun r => if r = e.channel.sender then x else if r = e.channel.receiver then y else u r
  have sync : Sync e u v :=
    ⟨by simpa [v] using a.step, by simpa [v, Ne.symm e.channel.distinct] using b.step,
      fun r out => by simp [v, out.1, out.2]⟩
  exact ⟨v, sync, h.after st sync⟩

private theorem sameEvent (h : Associated s u) (st : Step f s t) (sync : Sync e u v)
    (eq : f.control = e.control) : f = e := by
  obtain ⟨_, offer, _⟩ := (st.effect (h.symbolic _)).sender
  cases e with | mk c l a =>
    cases f with | mk b k z =>
      have equal : b = c ∧ k = l := by
        cases b; cases c; simp_all [Event.control]
      obtain ⟨rfl, rfl⟩ := equal
      have data : a = z := (offer.unique sync.send).1
      rw [data]

theorem Associated.reverse (h : Associated s u) (sync : Sync e u v) :
    ∃ t, Step e s t ∧ Associated t v := by
  obtain ⟨_, move, _⟩ := h.control.reverse sync.control
  obtain ⟨_, t, st, eq, _⟩ := liftStep move
  obtain rfl := sameEvent h st sync eq
  exact ⟨t, st, h.after st sync⟩


def Bisimulation (B : State n L → Network n L → Prop) : Prop :=
  ∀ ⦃s u⦄, B s u →
    (∀ ⦃e t⦄, Step e s t → ∃ v, Sync e u v ∧ B t v) ∧
    (∀ ⦃e v⦄, Sync e u v → ∃ t, Step e s t ∧ B t v)

theorem bisimulation : Bisimulation (Associated (n := n) (L := L)) :=
  fun _ _ h => ⟨fun _ _ => h.forward, fun _ _ => h.reverse⟩

def initial (xs : Fin n → Local n L 0 0) : Network n L :=
  fun r => .atType [] (xs r)

theorem Associated.initial {g : Source n L} {xs : Fin n → Local n L 0 0}
    (h : ∀ r, Projects r Fin.elim0 Fin.elim0 g.tree (xs r)) :
    Associated (start g) (initial xs) :=
  ⟨.initial g, fun _ => rfl, fun r => (h r).silent.related,
    fun r => .cursor (h r) (Includes.refl _) (List.prefix_refl _) rfl⟩

/-- Symbolic correspondence for closed, formed, projectable recursive
    protocols. Both directions match the entire event, including the
    fresh payload level and its predicate. -/
theorem Source.correspondence {g : Source n L} (h : g.Projectable) :
    ∃ xs : Fin n → Local n L 0 0, (∀ r, Projects r Fin.elim0 Fin.elim0 g.tree (xs r)) ∧
      ∃ B, Bisimulation B ∧ B (start g) (initial xs) := by
  let xs := fun r => Classical.choose (h r)
  have pr (r) : Projects r Fin.elim0 Fin.elim0 g.tree (xs r) := Classical.choose_spec (h r)
  exact ⟨xs, pr, Associated, bisimulation, .initial pr⟩

theorem Associated.forward_run {trace} (h : Associated s u) (path : Run Step trace s t) :
    ∃ v, Run Sync trace u v ∧ Associated t v := by
  induction path generalizing u with
  | empty => exact ⟨_, .empty, h⟩
  | cons st _ ih =>
    obtain ⟨_, move, next⟩ := h.forward st
    obtain ⟨_, rest, fin⟩ := ih next
    exact ⟨_, .cons move rest, fin⟩

theorem Associated.reverse_run {trace} (h : Associated s u) (path : Run Sync trace u v) :
    ∃ t, Run Step trace s t ∧ Associated t v := by
  induction path generalizing s with
  | empty => exact ⟨_, .empty, h⟩
  | cons st _ ih =>
    obtain ⟨_, move, next⟩ := h.reverse st
    obtain ⟨_, rest, fin⟩ := ih next
    exact ⟨_, .cons move rest, fin⟩

end Mpst.Refinement.Recursive
