import Mpst.Connection.Analysis.Prompt
import Mpst.Connection.Analysis.Certificate

namespace Mpst.Connection.Check

open Cfsm (Channel)
variable {n : Nat} {L : Type} [DecidableEq L] {ls : Fin n → Ty n L}

def waiting (ls : Fin n → Ty n L) (s : State n L) (c : Channel n) : Bool :=
  match s.queue c with
  | some (l :: _) =>
    !dormant ls s c.receiver &&
      (ports s c.receiver).contains (.recv c.sender l) &&
      (ports s c.receiver).all (fun p => match p with
        | .recv peer _ => peer == c.sender
        | _ => false)
  | _ => true

theorem Valid.ready {s : State n L} {c l xs} (valid : Valid s)
    (q : s.queue c = some (l :: xs)) (ok : waiting ls s c) :
    Ready (endpoints ls) s c l := by
  simp only [waiting, q, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    List.all_eq_true] at ok
  refine ⟨fun inactive => ?_, valid.offer.mpr ok.1.2, ?_, ?_⟩
  · have no := ok.1.1
    rw [valid.dormant_iff.mpr inactive] at no
    contradiction
  · intro p offer
    have h := ok.2 p (valid.offer.mp offer)
    cases p <;> simp_all
  · intro x y left right
    have agree {z} (step : LocalStep (.recv c.sender l) (s.ctrl c.receiver) z) :
        nextCtrl (input c l) c.receiver (s.ctrl c.receiver) = some z := by
      apply ((valid c.receiver).control (ls := ls)).mpr
      simpa [ControlRule, Event.port, Cfsm.Event.subject, endpoints] using step
    exact Option.some.inj ((agree left).symm.trans (agree right))

namespace Table
variable (g : Table n L)

def promptCheck (ls : Fin n → Ty n L) : Bool :=
  (List.finRange g.size).all fun i => (channels n).all (waiting ls (g.state i))

theorem prompt {depth} (pass : g.verify ls (some 1) depth) (extra : g.promptCheck ls) :
    Prompt (endpoints ls) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at pass
  have ok (i) := (pass.2 i).1.1.1.1
  intro s reach c l xs q
  obtain ⟨i, rfl⟩ := g.represented ok pass.1 reach
  have row := List.all_eq_true.mp extra i (List.mem_finRange i)
  exact (ok i).1.ready q (List.all_eq_true.mp row c (channels_all c))

theorem unbounded {depth} (pass : g.verify ls (some 1) depth) (extra : g.promptCheck ls) :
    Safe (endpoints ls) none ∧ Progress (endpoints ls) none :=
  (g.prompt pass extra).lift (g.verified pass).1 (g.verified pass).2

end Table
end Mpst.Connection.Check
