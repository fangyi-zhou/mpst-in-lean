import Mpst.Connection.Infer

namespace Mpst.Connection.Examples.DataChoice
open Choreography

abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev C : Fin 3 := 2
def ab : Cfsm.Channel 3 := ⟨A,B,by decide⟩
def ac : Cfsm.Channel 3 := ⟨A,C,by decide⟩
def bc : Cfsm.Channel 3 := ⟨B,C,by decide⟩

abbrev I := Interaction 3 Bool
def reply (l : Bool) : List I := [.message (reverse ab) l, .message bc l]
def replies : Global 3 Bool 0 :=
  binary (.message (reverse ab) true) (line (reply true).tail)
    (.message (reverse ab) false) (line (reply false).tail)

def quit : List I := [.message ab false, .message ac false]
def request : Global 3 Bool 0 :=
  binary (.message ab true) (single (.message ac true) replies)
    (.message ab false) (line quit.tail)
def protocol : Global 3 Bool 0 :=
  single (.connect ab true) (single (.connect ac true) (single (.connect bc true) request))

def localAt (g : Global 3 Bool 0) : Family 3 Bool := fun r => (project g r).getD .end

theorem replies_member : Fragment replies (localAt replies) := by
  refine Fragment.fork (a := .message (reverse ab) true) (b := .message (reverse ab) false)
    (u := line (reply true).tail) (v := line (reply false).tail)
    (x := fun r => line (view r (reply true))) (y := fun r => line (view r (reply false)))
    B (.finite (reply true)) (.finite (reply false)) ?_ ?_ <;> decide

theorem request_member : Fragment request (localAt request) := by
  refine Fragment.fork (a := .message ab true) (b := .message ab false)
    (u := single (.message ac true) replies) (v := line quit.tail)
    (x := prepend (.message ab true) (prepend (.message ac true) (localAt replies)))
    (y := fun r => line (view r quit))
    A (.prefix _ (.prefix _ replies_member)) (.finite quit) ?_ ?_ <;> decide

def locals := prepend (.connect ab true) (prepend (.connect ac true)
  (prepend (.connect bc true) (localAt request)))

theorem compiled : compile protocol = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

theorem nested_correspondence (k : Capacity) :
    Forward protocol locals k ∧ Backward protocol locals k := by
  have h : Fragment protocol locals :=
    .prefix (.connect ab true) (.prefix (.connect ac true) (.prefix (.connect bc true) request_member))
  exact h.correspondence compiled k

example : (certifiedCompile protocol 18).isSome := by decide

end Mpst.Connection.Examples.DataChoice
