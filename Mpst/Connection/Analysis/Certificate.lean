import Mpst.Connection.Analysis.Witness

namespace Mpst.Connection.Check

open Cfsm (Channel)
variable {n : Nat} {L : Type} [DecidableEq L]

instance : DecidableEq (State n L) := fun s t =>
  if h : (∀ r, s.ctrl r = t.ctrl r) ∧ (∀ c ∈ channels n, s.queue c = t.queue c) then
    isTrue (by
      have a := funext h.1
      have b := funext (fun c => h.2 c (channels_all c))
      cases s; cases t; simp_all)
  else isFalse (by intro eq; subst t; exact h ⟨fun _ => rfl, fun _ _ => rfl⟩)

namespace Table
variable (g : Table n L) {ls : Fin n → Ty n L} {k : Capacity}

instance (i : Fin g.size) : Decidable (g.Correct k i) := by unfold Correct; infer_instance

def verify (ls : Fin n → Ty n L) (k : Capacity) (depth : Nat) : Bool :=
  decide (g.state g.start = initial (endpoints ls)) &&
  (List.finRange g.size).all fun i =>
    decide (g.Correct k i) && clean ls (g.state i) &&
      g.actions ls depth i && g.requests depth i && g.drains depth i

theorem represented (ok : ∀ i, g.Correct k i)
    (init : g.state g.start = initial (endpoints ls)) {s} (reach : Reach (endpoints ls) k (initial (endpoints ls)) s) :
    ∃ i, g.state i = s := by
  obtain ⟨_, run⟩ := reach
  have base : ∃ i, g.state i = initial (endpoints ls) := ⟨_, init⟩
  generalize initial (endpoints ls) = t at run base
  induction run with
  | empty => exact base
  | cons step _ ih =>
    obtain ⟨i, rfl⟩ := base
    obtain ⟨j, _, eq⟩ := g.covers ok step
    exact ih ⟨j, eq⟩

theorem verified {depth} (pass : g.verify ls k depth) :
    Safe (endpoints ls) k ∧ Progress (endpoints ls) k := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at pass
  have ok (i) := (pass.2 i).1.1.1.1
  have progress (i) := g.progress ok (pass.2 i).1.1.2 (pass.2 i).1.2 (pass.2 i).2
  constructor
  · intro s reach err
    obtain ⟨i, rfl⟩ := g.represented ok pass.1 reach
    rcases err with bad | ⟨stuck, r, active⟩
    · exact (ok i).1.no_fault (pass.2 i).1.1.1.2 bad
    · exact active ((progress i).finished stuck r)
  · intro s reach
    obtain ⟨i, rfl⟩ := g.represented ok pass.1 reach
    exact progress i

end Table

/-- A terminal execution with an active participant refutes both properties. -/
def blocked (ls : Fin n → Ty n L) (k : Capacity) (s : State n L) :=
  decide (Valid s) && (moves k s).isEmpty && (List.finRange n).any (fun r => !dormant ls s r)

def replay (k : Capacity) : List (Event n L) → State n L → Option (State n L)
  | [], s => some s
  | e :: es, s => if Valid s then (fire k s e).bind (replay k es) else none

theorem replay_run {k} {s t : State n L} {trace} {ls : Fin n → Ty n L}
    (eq : replay k trace s = some t) : Run (Step (endpoints ls) k) trace s t := by
  induction trace generalizing s with
  | nil => cases eq; exact .empty
  | cons e es ih =>
    rw [replay] at eq
    split at eq
    · rename_i ok
      obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp eq
      exact .cons ((fire_iff ok).mp step) (ih rest)
    · cases eq

def deadlock (ls : Fin n → Ty n L) (k : Capacity) (trace : List (Event n L)) : Bool :=
  (replay k trace (initial (endpoints ls))).any (blocked ls k)

theorem refuted {ls : Fin n → Ty n L} {k trace} (bad : deadlock ls k trace) :
    ¬ Safe (endpoints ls) k ∧ ¬ Progress (endpoints ls) k := by
  unfold deadlock at bad
  cases eq : replay k trace (initial (endpoints ls)) with
  | none => rw [eq] at bad; contradiction
  | some t =>
    rw [eq] at bad
    change blocked ls k t = true at bad
    simp only [blocked, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
      List.any_eq_true, Bool.not_eq_true'] at bad
    obtain ⟨⟨ok, empty⟩, r, _, active⟩ := bad
    have live : ¬ Inactive (endpoints ls) t r := by rw [← ok.dormant_iff, active]; decide
    have stuck : Final (endpoints ls) k t := by
      intro e u step
      have mem := (mem_moves ok).mpr step
      rw [empty] at mem; contradiction
    have reach : Reach (endpoints ls) k (initial (endpoints ls)) t := ⟨_, replay_run eq⟩
    exact ⟨fun safe => safe reach (.inr ⟨stuck, r, live⟩),
      fun progress => live ((progress reach).finished stuck r)⟩

end Mpst.Connection.Check
