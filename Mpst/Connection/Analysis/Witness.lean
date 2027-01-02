import Mpst.Connection.Analysis.FaultCheck

namespace Mpst.Connection.Check

open Cfsm (Channel)
variable {n : Nat} {L : Type} [DecidableEq L]

/-- The table producer is untrusted. Each row must reproduce the full
    list of legal outgoing events and the corresponding residuals. -/
structure Table (n : Nat) (L : Type) where
  size : Nat
  start : Fin size
  state : Fin size → State n L
  out : Fin size → List (Event n L × Fin size)

namespace Table
variable (g : Table n L) {ls : Fin n → Ty n L} {k : Capacity}

def Correct (k : Capacity) (i : Fin g.size) :=
  Valid (g.state i) ∧
    (g.out i).map (fun p => (p.1, g.state p.2)) = moves k (g.state i)

theorem edge (ok : ∀ i, g.Correct k i) {i j a} (mem : (a,j) ∈ g.out i) :
    Step (endpoints ls) k a (g.state i) (g.state j) := by
  apply (mem_moves (ok i).1).mp
  rw [← (ok i).2]
  exact List.mem_map.mpr ⟨(a,j), mem, rfl⟩

theorem covers (ok : ∀ i, g.Correct k i) {i t a}
    (step : Step (endpoints ls) k a (g.state i) t) :
    ∃ j, (a,j) ∈ g.out i ∧ g.state j = t := by
  have mem := (mem_moves (ok i).1).mpr step
  rw [← (ok i).2] at mem
  obtain ⟨⟨e,j⟩, pos, eq⟩ := List.mem_map.mp mem
  cases eq
  exact ⟨_, pos, rfl⟩

def future (allow : Event n L → Bool) (goal : Fin g.size → Bool) :
    Nat → Fin g.size → Bool
  | 0, i => goal i
  | d+1, i => goal i || (g.out i).any fun p => allow p.1 && future allow goal d p.2

theorem witness (ok : ∀ i, g.Correct k i) {allow goal d i}
    (found : g.future allow goal d i) :
    ∃ j trace, Run (Step (endpoints ls) k) trace (g.state i) (g.state j) ∧
      (∀ a ∈ trace, allow a) ∧ goal j := by
  induction d generalizing i with
  | zero => exact ⟨_, _, .empty, by simp, found⟩
  | succ d ih =>
    rw [future, Bool.or_eq_true] at found
    rcases found with now | later
    · exact ⟨_, _, .empty, by simp, now⟩
    obtain ⟨⟨a,j⟩, mem, h⟩ := List.any_eq_true.mp later
    obtain ⟨pass, rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u, trace, run, each, done⟩ := ih rest
    refine ⟨u, a :: trace, .cons (g.edge ok mem) run, ?_, done⟩
    intro e pos
    rcases List.mem_cons.mp pos with rfl | more
    · exact pass
    · exact each e more

def idle (r : Fin n) (e : Event n L) := (e.port r).isNone

theorem silent (ok : ∀ i, g.Correct k i) {r goal d i}
    (found : g.future (idle r) goal d i) :
    ∃ j, Without (endpoints ls) k r (g.state i) (g.state j) ∧ goal j := by
  obtain ⟨j, trace, run, each, done⟩ := g.witness (ls := ls) ok found
  exact ⟨_, ⟨trace, run, fun a mem ne => ne (Option.isNone_iff_eq_none.mp (each a mem))⟩, done⟩

def actions (ls : Fin n → Ty n L) (d : Nat) (i : Fin g.size) :=
  (List.finRange n).all fun r => dormant ls (g.state i) r ||
    g.future (fun _ => true) (fun j => (g.out j).any fun p => (p.1.port r).isSome) d i

def requests (d : Nat) (i : Fin g.size) :=
  (List.finRange n).all fun r => (ports (g.state i) r).all fun p =>
    match p with
    | .request x l => g.future (idle r)
        (fun j => (ports (g.state j) x).contains (.accept r l)) d i
    | _ => true

def drains (d : Nat) (i : Fin g.size) :=
  (channels n).all fun c => g.future (idle c.sender)
    (fun j => ((g.state j).queue c).getD [] |>.isEmpty) d i

theorem progress (ok : ∀ i, g.Correct k i) {i d}
    (act : g.actions ls d i) (req : g.requests d i) (drain : g.drains d i) :
    ProgressAt (endpoints ls) k (g.state i) := by
  constructor
  · intro r active
    have found := List.all_eq_true.mp act r (List.mem_finRange r)
    rcases Bool.or_eq_true_iff.mp found with sleep | path
    · exact (active ((ok i).1.dormant_iff.mp sleep)).elim
    obtain ⟨j, trace, run, _, atGoal⟩ := g.witness (ls := ls) ok path
    obtain ⟨⟨e,u⟩, mem, who⟩ := List.any_eq_true.mp atGoal
    exact ⟨_, e, _, ⟨trace, run⟩, Option.isSome_iff_ne_none.mp who, g.edge ok mem⟩
  · intro c l offer
    have path := List.all_eq_true.mp (List.all_eq_true.mp req _ (List.mem_finRange _)) _
      ((ok i).1.offer.mp offer)
    obtain ⟨j, run, acc⟩ := g.silent (ls := ls) ok path
    exact ⟨_, run, (ok j).1.offer.mpr (by simpa using acc)⟩
  · intro c
    obtain ⟨j, run, empty⟩ := g.silent (ls := ls) ok (List.all_eq_true.mp drain c (channels_all c))
    refine ⟨_, run, ?_⟩
    cases h : (g.state j).queue c <;> simp_all

end Table
end Mpst.Connection.Check
