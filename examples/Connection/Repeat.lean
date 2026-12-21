import Mpst.Connection.Cyclic

namespace Mpst.Connection.Examples.Repeat
open Choreography

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev C : Fin 3 := 2
def ab : Cfsm.Channel 3 := ⟨A,B,by decide⟩
def ac : Cfsm.Channel 3 := ⟨A,C,by decide⟩

abbrev I := Interaction 3 Bool
def notifyB (l : Bool) : I := .message ab l
def notifyC (l : Bool) : I := .message ac l

/-- At every iteration A makes a fresh decision. The two sends and
    their corresponding receives are independently scheduled. -/
def decision : Global 3 Bool 0 :=
  .mu (.branch () (notifyB true) [] (.branch () (notifyC true) [] (.var 0) .nil)
    (.cons (notifyB false) [] (.branch () (notifyC false) [] .end .nil) .nil))

def protocol := single (.connect ab true) (single (.connect ac true) decision)
def controls : Family 3 Bool := fun r => (project decision r).getD .end
def locals := prepend (.connect ab true) (prepend (.connect ac true) controls)

theorem compiled : compile protocol = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

inductive Nodes : Cut 3 Bool where
  | initial : Nodes protocol locals
  | recur : Nodes decision controls

def stopArm : List I := [notifyB false, notifyC false]
def back := prepend (notifyB true) (prepend (notifyC true) controls)

theorem closed : Closed Nodes := by
  intro g ls node
  cases node with
  | initial =>
    exact .prefix (.connect ab true) (.prefix (.connect ac true)
      (.again (by decide) .recur))
  | recur =>
    apply Layer.openHead
    refine Layer.fork (a := notifyB true) (b := notifyB false)
      (u := single (notifyC true) decision) (v := single (notifyC false) .end)
      (x := back) (y := fun r => line (view r stopArm)) A ?_ (.done (.finite stopArm)) ?_ ?_
    · exact .prefix (notifyB true) (.prefix (notifyC true) (.again (by decide) .recur))
    · decide
    · decide

theorem repeat_correspondence (k : Capacity) :
    Forward protocol locals k ∧ Backward protocol locals k :=
  closed.correspondence .initial compiled k

end Mpst.Connection.Examples.Repeat
