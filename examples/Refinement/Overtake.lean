import Mpst.Refinement

namespace Mpst.Refinement.Recursive.Overtake
open Scoped

def ab : Channel (Fin 4) := ⟨0, 1, by decide⟩
def cd : Channel (Fin 4) := ⟨2, 3, by decide⟩
def ty {k} : Refinement (Fin k) := ⟨.int, .bool true⟩
def zero {k} : Arg k := some ⟨.int, .int 0⟩
def knows (r : Fin 4) := r == 0

def body : Global 4 String 1 1 :=
  .choice (m := 0) ab (fun _ => "Foo") (fun _ => ty) fun _ =>
    .choice (m := 0) cd (fun _ => "Bar") (fun _ => ty) fun _ => .call 0 zero

def source : Source 4 String where
  tree := .loop knows ty zero body
  formed := by
    refine .loop trivial (by decide) ⟨0, rfl⟩ ?_ ?_ ?_
    · intro r h; have e : r = 0 := by simpa [knows] using h
      subst r; decide
    · exact .intro (ty := ty) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
    exact .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
      .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
        .call (.intro (ty := ty) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩)

def bar (i : Nat) : Event 4 String := ⟨cd, "Bar", stamp (ty (k := i))⟩
def foo (i : Nat) : Event 4 String := ⟨ab, "Foo", stamp (ty (k := i))⟩

-- Each iteration allocates a parameter, Foo, then Bar. Both Bars
-- can fire before either Foo. Resuming Foo uses the original level.
def round {k} (Γ : World 4 (Fin k)) :=
  bindData (bindData (bindData Γ knows ty) (fun r => Loop.active r ab) ty)
    (fun r => Loop.active r cd) ty

def loopAt (k : Nat) : Global 4 String k 0 :=
  (.loop knows ty zero
    (.choice (m := 0) ab (fun _ => "Foo") (fun _ => ty) fun _ =>
      .choice (m := 0) cd (fun _ => "Bar") (fun _ => ty) fun _ => .call 0 zero))

def again {k} (Γ : World 4 (Fin k)) : State 4 String := .cursor Γ (loopAt k)

def first := round (k := 0) []
def second := round first

theorem run : Run Step [bar 2, bar 5, foo 1, foo 4] (start source) (again second) := by
  refine .cons (show Step (bar 2) (start source) (.hold (foo 1) (again first)) from ?_)
    (.cons ?_ (.cons .resume (.cons .resume .empty)))
  · apply Step.loop
    apply Step.pass
    · unfold Independent Silent.Outside; decide
    simp only [after, inst, restart, Fin.cases_zero]
    exact Step.select (m := 0) (c := cd) (ls := fun _ => "Bar") (ty := fun _ => ty)
      (next := fun _ => loopAt _) 0
  · apply Step.cross
    · unfold Independent Silent.Outside; decide
    apply Step.loop
    apply Step.pass
    · unfold Independent Silent.Outside; decide
    simp only [after, inst, restart, Fin.cases_zero]
    exact Step.select (m := 0) (c := cd) (ls := fun _ => "Bar") (ty := fun _ => ty)
      (next := fun _ => loopAt _) 0

example : Sound (again second) := (Sound.initial source).run run
example : (again second).world.map Entry.name = List.range 6 := by rfl

example : (State.hold (foo 1) (.hold (foo 4) (again second))).world.map
    (fun a => (a.name, a.mode.phase)) =
    [(0, .actual), (1, .pending), (2, .actual), (3, .actual), (4, .pending), (5, .actual)] := rfl

def locals (r : Fin 4) := candidate r Fin.elim0 Fin.elim0 source.tree

theorem projects (r : Fin 4) : Projects r Fin.elim0 Fin.elim0 source.tree (locals r) := by
  have roles : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases roles with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, .loop (.choice (by intro i j _; omega)
      (by intro _ i j ne; exact (ne (by omega)).elim)
      (fun _ => .choice (by intro i j _; omega)
        (by intro _ i j ne; exact (ne (by omega)).elim) (fun _ => .call)))⟩

example : ∃ v, Run Sync [bar 2, bar 5, foo 1, foo 4] (initial locals) v ∧
    Associated (again second) v ∧ ConfigurationProgress v :=
  source.globalTypeSafety projects run

example {trace v} (path : Run Sync trace (initial locals) v) :
    ∃ t, Run Step trace (start source) t ∧ Associated t v :=
  (Associated.initial (g := source) projects).reverse_run path

example {trace v} (path : Run Sync trace (initial locals) v) : ConfigurationProgress v :=
  source.typeSafety projects path

end Mpst.Refinement.Recursive.Overtake
