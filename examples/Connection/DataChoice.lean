import Mpst.Connection.Correspondence.Complete

namespace Mpst.Connection.Examples.DataChoice
open Choreography

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev C : Fin 3 := 2
def ab : Cfsm.Channel 3 := ⟨A,B,by decide⟩
def ac : Cfsm.Channel 3 := ⟨A,C,by decide⟩
def bc : Cfsm.Channel 3 := ⟨B,C,by decide⟩

def replies : Global 3 Bool 0 :=
  binary (.message (reverse ab) true) (single (.message bc true) .end)
    (.message (reverse ab) false) (single (.message bc false) .end)

def request : Global 3 Bool 0 :=
  binary (.message ab true) (single (.message ac true) replies)
    (.message ab false) (single (.message ac false) .end)

def protocol : Global 3 Bool 0 :=
  single (.connect ab true) (single (.connect ac true) (single (.connect bc true) request))

def locals (r : Fin 3) := (project protocol r).getD .end

theorem compiled : compile protocol = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

theorem nested_correspondence (k : Capacity) :
    Forward protocol locals k ∧ Backward protocol locals k :=
  projected_correspondence compiled k

example : (verifiedCompile protocol).isSome := by decide

end Mpst.Connection.Examples.DataChoice
