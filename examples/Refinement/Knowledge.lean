import Mpst.Refinement

namespace Mpst.Refinement.Examples

def pending : Entry Nat Bool (Knowledge 3) := ⟨0, true, ⟨fun r => r != 2, .pending⟩⟩
def actual := pending.map Knowledge.promote

example : expand actual [pending] = some [actual] := by rfl
example : expand pending [actual] = none := by rfl
example : project 0 [pending] = [⟨0, true, .pending⟩] := by rfl
example : project 1 [actual] = [⟨0, true, .omega⟩] := by rfl
example : project 2 [actual] = [⟨0, true, .zero⟩] := by rfl
example : expand (pending.map (Knowledge.atRole 2)) (project 2 [actual]) =
    some (project 2 [actual]) := by rfl
example : expand ({ actual with ty := false }) [actual] = none := by rfl
example : expand ({ actual with mode := ⟨fun _ => true, .actual⟩ }) [actual] = none := by rfl
example : expand (⟨0, true, Mode.omega⟩ : Entry Nat Bool Mode) (project 2 [actual]) =
    none := by rfl

end Mpst.Refinement.Examples
