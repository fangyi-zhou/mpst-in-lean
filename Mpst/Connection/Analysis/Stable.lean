import Mpst.Connection.Analysis.Obstruction

namespace Mpst.Connection.Splice
open Check

def drained (s : World) : Bool :=
  (channels 5).all fun c => (s.queue c).getD [] |>.isEmpty

def stableCheck (g : Table 5 Nat) :=
  (List.finRange g.size).all fun i => g.future (fun _ => true) (fun j => drained (g.state j)) 70 i

theorem stableCheck_ok : stableCheck graph := by native_decide

theorem tally : graph.size = 1968 := by native_decide

theorem stable {s} (reach : Reach (endpoints locals) (some 1) start s) :
    ∃ t, Reach (endpoints locals) (some 1) s t ∧ ∀ c, t.queue c = none ∨ t.queue c = some [] := by
  have pass := checked
  simp only [Table.verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at pass
  have ok (i) := (pass.2 i).1.1.1.1
  obtain ⟨i, rfl⟩ := graph.represented ok pass.1 reach
  have found := List.all_eq_true.mp stableCheck_ok i (List.mem_finRange i)
  obtain ⟨j, trace, run, _, done⟩ := graph.witness (ls := locals) ok found
  refine ⟨_, ⟨trace, run⟩, fun c => ?_⟩
  have empty := List.all_eq_true.mp done c (channels_all c)
  cases eq : (graph.state j).queue c <;> simp_all only [Option.getD_some,
    List.isEmpty_iff, true_or, false_or, reduceCtorEq]

end Mpst.Connection.Splice
