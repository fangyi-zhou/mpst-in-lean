import Mpst.Connection.Correspondence.Complete

namespace Mpst.Connection.Examples.Optional
open Choreography

def ca : Cfsm.Channel 3 := ⟨0, 1, by decide⟩
def cs : Cfsm.Channel 3 := ⟨0, 2, by decide⟩

/-- The customer can request arbitrarily many quotes before connecting
    to the supplier to pay and telling the agent to book. -/
def offers : Global 3 String 0 :=
  .mu (.branch () (.message ca "quote") [] (.var 0)
    (.cons (.connect cs "pay") [] (.branch () (.message ca "book") [] .end .nil) .nil))

def protocol := single (.connect ca "open") offers
def supplier : Local 3 String 0 := .mu (.branch () (.accept 0 "pay") [] .end .nil)

example : project offers 2 = some supplier := by decide
theorem skipped (rounds : Nat) :
    let w := List.replicate rounds (Interaction.message ca "quote")
    Route offers w ∧ view 2 w = [] := by
  induction rounds with
  | zero => exact ⟨.stop, rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ]
    exact ⟨.unfold (.choose .here ih.1), ih.2⟩

def locals (r : Fin 3) := (project protocol r).getD .end

theorem compiled : compile protocol = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

theorem correspondence (k : Capacity) :
    Forward protocol locals k ∧ Backward protocol locals k :=
  projected_correspondence compiled k

example : (verifiedCompile protocol).isSome := by decide

-- Syntactic re-projection after unfolding need not recover the local control.
theorem unfolded_projection_fails : project (expose offers) 2 = none := by decide

end Mpst.Connection.Examples.Optional
