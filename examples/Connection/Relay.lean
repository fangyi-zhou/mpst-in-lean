import Mpst.Connection.Infer

namespace Mpst.Connection.Examples
open Choreography

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev C : Fin 3 := 2
def ab : Cfsm.Channel 3 := ⟨A,B,by decide⟩
def ac : Cfsm.Channel 3 := ⟨A,C,by decide⟩
def bc : Cfsm.Channel 3 := ⟨B,C,by decide⟩

abbrev I := Interaction 3 Bool
def setup : List I := [.connect ab true, .connect ac true, .connect bc true]
def tick : I := .message ab false
def restOfRound : List I := [.message bc true, .message (reverse ac) false]
def quit : List I := [.connect ab false, .connect ac false, .message ac true]

/-- A invites both peers to a repeating relay or a single final notification. -/
def relay : Global 3 Bool 0 :=
  binary (.connect ab true) (periodic setup.tail (tick :: restOfRound))
    (.connect ab false) (line quit.tail)

def participants : Family 3 Bool := fun r => (project relay r).getD .end

theorem compiled : compile relay = some (endpoints participants) := by
  apply compile_iff.mpr
  decide

theorem member : Fragment relay participants := by
  refine Fragment.fork (a := .connect ab true) (b := .connect ab false)
    (u := periodic setup.tail (tick :: restOfRound)) (v := line quit.tail)
    (x := periodicLocals setup (tick :: restOfRound)) (y := fun r => line (view r quit))
    A (.repeating setup tick restOfRound) (.finite quit) ?_ ?_
  · decide
  · decide

theorem relay_correspondence (k : Capacity) :
    Forward relay participants k ∧ Backward relay participants k :=
  member.correspondence compiled k

example : (certifiedCompile relay 18).isSome := by decide

end Mpst.Connection.Examples
