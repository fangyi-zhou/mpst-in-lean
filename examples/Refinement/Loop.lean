import Mpst.Refinement

namespace Mpst.Refinement.Loop.Example
open Scoped Linear

abbrev X := Fin 3
def foo : Message 4 String X := ⟨⟨0,1,by decide⟩, "Foo", 1, .int, .bool true⟩
def bar : Message 4 String X := ⟨⟨2,3,by decide⟩, "Bar", 2, .int, .bool true⟩
def loop : Template 4 String X .int :=
  ⟨0, .bool true, fun r => r == 0 || r == 1, .int 0, [foo, bar], .add (.var 0 .int) (.int 1)⟩

/-- A participates in the binder but not syntactically in the bare call. -/
example : participates 0 loop.body = true := rfl
example : (openBody .syntactic loop 0 0).2 = none := rfl

theorem literal_mismatch :
    projectUnfolded .syntactic 0 (unfoldGlobal loop 0) ≠ unfoldLocal .syntactic loop 0 0 := by
  intro eq
  have tails := congrArg Prod.snd eq
  change some _ = none at tails
  cases tails

example : projectUnfolded .throughCall 0 (unfoldGlobal loop 0) =
    unfoldLocal .throughCall loop 0 0 := project_unfold loop 0 0

example : (unfoldGlobal loop 0).init = .add (.var (0,0) .int) (.int 1) := rfl
example : (unfoldGlobal loop 0).param = (1,0) := rfl
example : (unfoldGlobal loop 0).update = .add (.var (1,0) .int) (.int 1) := rfl
example : (openBody .throughCall loop 2 0).2 = some none := rfl

theorem valid : Admissible loop := by
  constructor
  · exact ⟨0, rfl⟩
  · exact by decide
  · decide
  · exact Checks.cons (m := foo) (ms := [bar]) trivial (Checks.cons (m := bar) (ms := []) trivial (.stop .end))
  · exact fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
  · intro r h
    refine ⟨?_, trivial, fun _ _ => rfl⟩
    change Available _ 0 .int ∧ True
    refine ⟨⟨⟨.int, .bool true⟩, rfl, ?_⟩, trivial⟩
    change (r == 0 || r == 1) = true at h
    simp [project, bindings, parameter, Entry.map, Knowledge.atRole, loop, h]

def bad : Template 4 String X .int :=
  { loop with knows := fun r => r == 0 || r == 2, update := .var 1 .int }

example : Typed (project 0 (bindings bad)) bad.update bad.invariant := by
  refine ⟨?_, trivial, fun _ _ => rfl⟩
  exact ⟨⟨.int, .bool true⟩, rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem bad_update : ¬ Admissible bad := by
  intro ok
  obtain ⟨_, _, mem⟩ := (ok.update 2 rfl).reads
  simp [project, bindings, parameter, Entry.map, Knowledge.atRole, bad, loop,
    Payload.globalEntry, foo, bar] at mem

end Mpst.Refinement.Loop.Example
