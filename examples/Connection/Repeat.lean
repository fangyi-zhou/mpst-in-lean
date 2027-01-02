import Mpst.Connection.Correspondence.Complete

namespace Mpst.Connection.Examples.Repeat
open Choreography

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev C : Fin 3 := 2
def ab : Cfsm.Channel 3 := ⟨A,B,by decide⟩
def bc : Cfsm.Channel 3 := ⟨B,C,by decide⟩

abbrev I := Interaction 3 Bool
def notifyB (l : Bool) : I := .message ab l
def notifyC (l : Bool) : I := .message bc l

/-- At every iteration A makes a fresh decision. B forwards the label
    to C. A may send again before C receives the previous label. -/
def decision : Global 3 Bool 0 :=
  .mu (.branch () (notifyB true) [] (.branch () (notifyC true) [] (.var 0) .nil)
    (.cons (notifyB false) [] (.branch () (notifyC false) [] .end .nil) .nil))

def protocol := single (.connect ab true) (single (.connect bc true) decision)
def locals (r : Fin 3) := (project protocol r).getD .end

-- C learns the choice solely from B.
example : project decision C = some (.mu (.branch () (.recv B true) [] (.var 0)
    (.cons (.recv B false) [] .end .nil))) := by decide

theorem compiled : compile protocol = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

theorem repeat_correspondence (k : Capacity) :
    Forward protocol locals k ∧ Backward protocol locals k :=
  projected_correspondence compiled k

example : (verifiedCompile protocol).isSome := by decide

end Mpst.Connection.Examples.Repeat
