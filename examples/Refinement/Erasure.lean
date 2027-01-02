import Mpst.Refinement
import Mpst.Scoped.Projection.Plain
import Mpst.Scoped.Projection.Full

namespace Mpst.Refinement.Recursive.Erasure
open Scoped

abbrev R := Fin 3
def ca : Channel R := ⟨2, 0, by decide⟩
def ab : Channel R := ⟨0, 1, by decide⟩
def bc : Channel R := ⟨1, 2, by decide⟩
def ty {k} : Refinement (Fin k) := ⟨.int, .bool true⟩
def zero {k} : Arg k := some ⟨.int, .int 0⟩
def knows (r : R) := r == 0

def loopBody : Global 3 Bool 2 1 :=
  .choice (m := 1) ab (fun i => i == 0) (fun _ => ty)
    (fun i => if i = 0 then .call 0 zero else .stop)

/-- C starts the session. Only A and B participate in the remaining loop. -/
def witness : Source 3 Bool where
  tree := .choice (m := 0) ca (fun _ => true) (fun _ => ty)
    (fun _ => .loop knows ty zero loopBody)
  formed := by
    refine .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
      .loop trivial (by decide) ⟨0, rfl⟩ ?_ ?_ ?_
    · intro r h; have e : r = 0 := by simpa [knows] using h
      subst r; decide
    · exact .intro (ty := ty) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
    refine .choice (by decide) (fun _ _ => trivial) ?_
    intro i
    split
    · exact .call (.intro (ty := ty) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩)
    · exact .stop

def atC : Local 3 Bool 0 0 :=
  .choice (m := 0) (.act .send 0) (fun _ => true) (fun _ => ty) (fun _ => .stop)

theorem projectionC : Projects 2 Fin.elim0 Fin.elim0 witness.tree atC :=
  ⟨rfl, .choice (by intro i j _; omega) (by simp) (fun _ => .stop)⟩

theorem projectable : witness.Projectable := by
  intro r
  have roles : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases roles with rfl | rfl | rfl
  · refine ⟨_, rfl, .choice (by intro i j _; omega) (by intro e; contradiction)
      (fun _ => .loop (.choice (by decide) (by intro e; contradiction) ?_))⟩
    intro i
    have h : i = 0 ∨ i = 1 := by revert i; decide
    rcases h with rfl | rfl
    · exact .call
    · exact .stop
  · refine ⟨_, rfl, .choice (by intro i j _; omega)
      (by intro _ i j ne; exact (ne (by omega)).elim)
      (fun _ => .loop (.choice (by decide) (by intro e; contradiction) ?_))⟩
    intro i
    have h : i = 0 ∨ i = 1 := by revert i; decide
    rcases h with rfl | rfl
    · exact .call
    · exact .stop
  · exact ⟨_, projectionC⟩

abbrev G := Scoped.Global R Bool Base
abbrev T := Scoped.Local R Bool Base

def expected : T 0 := .branch (.send, 0) true [.int] .end .nil
example : Scoped.Global.project 2 (erase witness.tree) = some expected := by decide

-- Graph reification wraps the visible head in a vacuous binder.
def reified : T 0 := .mu (.branch (.send, 0) true [.int] .end .nil)
#guard Scoped.Global.projectFull 2 (erase witness.tree) == some reified
example : Term.Exposes reified expected := .unfold .branch

/-- Necessary clauses of the bottom-up Chapter 2 definition. Only the
    two-way bystander choice and singleton send are needed here. Leaving
    all other cases unconstrained makes the obstruction independent of
    merge order, overlap rules and the treatment of successful binders. -/
structure BottomUp (r : R) where
  proj : ∀ {d}, G d → Option (T d)
  merge : ∀ {d}, T d → T d → Option (T d)
  done : ∀ {d}, proj (.end : G d) = some .end
  var : ∀ {d} (i : Fin d), proj (.var i) = some (.var i)
  incompatible : ∀ {d} (i : Fin d), merge (.var i) .end = none
  bystander : ∀ {d} (c : Channel R) l j a b (g h : G d), Silent.Outside r c →
    proj (.branch c l a g (.cons j b h .nil)) =
      (do let x ← proj g; let y ← proj h; merge x y)
  binder : ∀ {d} (g : G (d+1)), proj g = none → proj (.mu g) = none
  sender : ∀ {d} (c : Channel R) l a (g : G d), r = c.sender → proj g = none →
    proj (.branch c l a g .nil) = none

theorem chapterTwoFails (P : BottomUp 2) : P.proj (erase witness.tree) = none := by
  change P.proj (.branch ca true [.int] (.mu
    (.branch ab true [.int] (.var 0) (.cons false [.int] .end .nil))) .nil : G 0) = none
  apply P.sender _ _ _ _ rfl
  apply P.binder
  rw [P.bystander _ _ _ _ _ _ _ ⟨by decide, by decide⟩, P.var, P.done]
  exact P.incompatible 0

theorem mismatch (P : BottomUp 2) :
    witness.Projectable ∧ Projects 2 Fin.elim0 Fin.elim0 witness.tree atC ∧
    P.proj (erase witness.tree) ≠ some expected :=
  ⟨projectable, projectionC, by simp [chapterTwoFails P]⟩

-- Independent check of the disjoint-input case, where plain and full
-- merge are genuinely different.
def tell (l : Bool) : G 0 := .branch bc l [.int] .end .nil
def choice : G 0 := .branch ab true [.int] (tell true) (.cons false [.int] (tell false) .nil)
example : Scoped.Global.project 2 choice = none := by decide
def merged : T 0 := .mu (.branch (.receive, 1) true [.int] .end (.cons false [.int] .end .nil))
#guard Scoped.Global.projectFull 2 choice == some merged


-- The repaired binder test returns end before trying to merge t and end.
theorem repaired : Basic.eraseLocal atC = some expected ∧
    Basic.project 2 Fin.elim0 (erase witness.tree) = some expected := by
  obtain ⟨out, loc, proj⟩ := Basic.commutes projectionC
  have eq : Basic.eraseLocal atC = some expected := rfl
  rw [eq] at loc
  cases loc
  exact ⟨eq, proj⟩

example : Basic.project 2 Fin.elim0 choice =
    some (.branch (.receive, 1) true [.int] .end (.cons false [.int] .end .nil)) := by decide

-- The merge rule itself is unchanged.
example : Basic.merge (.var 0 : T 1) .end = none := rfl
example : Basic.merge (expected : T 0) (.branch (.send, 0) false [.int] .end .nil) = none := by
  decide
example : Basic.merge expected (.branch (.send, 0) true [.bool] .end .nil) = none := by decide
example : Basic.merge expected expected = some expected := by decide

end Mpst.Refinement.Recursive.Erasure
