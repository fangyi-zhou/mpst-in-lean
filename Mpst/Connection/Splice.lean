import Mpst.Connection.Projection

namespace Mpst.Connection.Splice

abbrev G := Global 5 Nat
abbrev T := Local 5 Nat 0
abbrev R := Fin 5
abbrev A : R := 0
abbrev B : R := 1
abbrev C : R := 2
abbrev D : R := 3
abbrev H : R := 4

variable {d : Nat}
def msg (x y : R) (l : Nat) (g : G d) (ne : x ≠ y := by decide) : G d :=
  .branch () (.message ⟨x,y,ne⟩ l) [] g .nil
def link (x y : R) (g : G d) (ne : x ≠ y := by decide) : G d :=
  .branch () (.connect ⟨x,y,ne⟩ 0) [] g .nil

-- A choice between outputs, retaining the branch-specific peer.
def alt (x y : R) (l : Nat) (g : G d) (z : R) (m : Nat) (h : G d)
    (xy : x ≠ y := by decide) (xz : x ≠ z := by decide) : G d :=
  .branch () (.message ⟨x,y,xy⟩ l) [] g (.cons (.message ⟨x,z,xz⟩ m) [] h .nil)

def secondWriter : G d :=
  msg C D 1 (alt C D 2 (msg D C 3 (msg C B 5 (msg B C 1 .end)))
    B 4 (msg B C 1 (msg C D 0 (msg D C 3 .end))))

def writers : G d :=
  msg A D 6 (msg A B 1 (alt A B 2
    (msg B A 3 (msg A D 5 (msg D A 1 (msg B C 7 secondWriter))))
    D 4 (msg D A 1 (msg A B 0 (msg B A 3 (msg B C 6 secondWriter))))))

def lastReply (flag tag : Nat) : G d :=
  msg A D flag (msg A C tag (msg C D 1 (msg D C 3 (alt C D 2 .end D 0 .end))))

def firstReply (tag kick : Nat) : G d :=
  msg C A tag (msg A B 1 (msg B A 3 (msg A D kick (msg D A 1
    (alt A B 2 (lastReply 5 9) B 0 (lastReply 4 8))))))

def readers : G d :=
  msg B C 6 (msg B C 1 (alt C B 4 (firstReply 8 6) B 5 (firstReply 9 7)))

def notify (l m : Nat) (g : G d) : G d :=
  msg H B m (msg H C l (msg H D m g))

-- The third branch skips B and D. Under the draft policy its inner binder projects to end
-- at both, although the back edge returns to the outer choice.
def stage : G 1 :=
  .mu (.branch () (.message ⟨H,A,by decide⟩ 12) [] (notify 12 10 readers)
    (.cons (.message ⟨H,A,by decide⟩ 13) [] (notify 13 11 (.var 0))
      (.cons (.message ⟨H,A,by decide⟩ 14) []
        (msg H C 14 (.mu (msg H A 15 (msg H C 15 (.var 2))))) .nil)))

def source : G 0 :=
  link A B <| link B C <| link C D <| link D A <| link A C <|
  link H A <| link H B <| link H C <| link H D <|
  .mu (alt H A 10 (notify 10 10 writers) A 11 (notify 11 11 stage))

theorem draft_accepted : (BinderPolicy.draft.compile source).isSome := by native_decide

theorem rejected : compile source = none := by
  have h : (compile source).isNone := by native_decide
  exact Option.isNone_iff_eq_none.mp h

theorem blocked_jumps : project source B = none ∧ project source D = none := by native_decide

end Mpst.Connection.Splice
