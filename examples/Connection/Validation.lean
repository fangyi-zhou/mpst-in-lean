/- (*# Connection #*) -/
import Mpst.Connection

namespace Example.Connection.Validation

open Mpst Mpst.Connection

def ab : Cfsm.Channel 2 := ⟨0, 1, by decide⟩

-- Both endpoints project, but there was no handshake before the message.
def missing : Global 2 Bool 0 := .branch () (.message ab true) [] .end .nil

def locals (r : Fin 2) : Local 2 Bool 0 :=
  if r = 0 then .branch () (.send 1 true) [] .end .nil
  else .branch () (.recv 0 true) [] .end .nil

theorem missing_handshake :
    compile missing = some (endpoints locals) ∧ ∀ k, ¬ Safe (endpoints locals) k := by
  refine ⟨compile_iff.mpr ⟨rfl, rfl, by decide⟩, ?_⟩
  intro k safe
  exact safe ⟨[], .empty⟩ (.inl (.unconnected (l := true) ab ⟨.end, LocalStep.choose .here⟩ rfl))

-- After a choice only the chooser and that branch's peer are enabled.
-- The uninformed third party cannot open the next link.
def uninformed : Global 3 Bool 0 :=
  .branch () (.connect ⟨0, 1, by decide⟩ true) []
    (.branch () (.connect ⟨2, 1, by decide⟩ true) [] .end .nil)
    (.cons (.connect ⟨0, 1, by decide⟩ false) [] .end .nil)

example : enabled (fun _ => true) uninformed = false := by decide
example : (compile uninformed).isSome = false := by decide

-- Disconnect is a joint global prefix, not a branch selection.
def mixed : Global 2 Bool 0 :=
  .branch () (.connect ab true) [] .end (.cons (.disconnect ab) [] .end .nil)

example : (compile mixed).isSome = false := by decide

-- A duplicate handshake label would make both local menus ambiguous.
def duplicate : Global 2 Bool 0 :=
  .branch () (.connect ab true) [] .end (.cons (.connect ab true) [] .end .nil)

example : (compile duplicate).isSome = false := by decide

open Choreography

-- Even an unsafe protocol can have matching global and local behaviour.
example (k : Capacity) : Forward missing locals k ∧ Backward missing locals k :=
  projected_correspondence missing_handshake.1 k

-- The input label alone cannot distinguish accept from receive.
-- This deliberately tests correspondence independently of connectivity.
def reuse : Global 2 Bool 0 :=
  binary (.connect ab true) .end (.message ab true) .end

example : (verifiedCompile reuse).isSome := by decide
example (k : Capacity) : Forward reuse (guess reuse) k ∧ Backward reuse (guess reuse) k :=
  projected_correspondence (compile_iff.mpr (by decide)) k

theorem outside_label_check (fuel : Nat) : certifies reuse fuel = false := by
  cases fuel <;> rfl

end Example.Connection.Validation
