import Mpst.Refinement

namespace Mpst.Refinement.Recursive.Example

abbrev R := Fin 4
def natTy {k} : Refinement (Fin k) := ⟨.int, .bool true⟩
def zero {k} : Arg k := some ⟨.int, .int 0⟩
def knows (r : R) := r == 0
def noneLive : Fin 0 → Bool := Fin.elim0

/-- The inner loop can either repeat or jump to the outer loop.
    Inside Bar the old outer parameter is three data binders away. -/
def inner : Global 4 Bool 3 2 :=
  .choice (m := 1) ⟨2, 3, by decide⟩ (fun i => i == 0) (fun _ => natTy)
    (fun i => if i = 0 then .call 1 (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)
      else .call 0 zero)

def outer : Global 4 Bool 1 1 :=
  .choice (m := 0) ⟨0, 1, by decide⟩ (fun _ => true) (fun _ => natTy)
    (fun _ => .loop (fun r => r == 2) natTy zero inner)

example : occurs 0 (push false (push false noneLive)) inner = false := by decide
example : occurs 0 (push false (push true noneLive)) inner = true := by decide
example (r : R) : occurs r noneLive (unfold knows natTy outer) =
    occurs r noneLive (.loop knows natTy zero outer) :=
  occurs_unfold r outer noneLive knows natTy zero

-- Instantiating t under the inner binder leaves the update in the
-- call site's scope. The new body gets its own parameter at index 0.
example : inst (lift (restart knows natTy outer)) (Fin.elim0 : Fin 0 → Fin 4)
    (.call (Fin.succ (0 : Fin 1)) (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)) =
    .loop knows natTy (some ⟨.int, .add (.var 3 .int) (.int 1)⟩)
      (rename (Scoped.liftRenaming id) (Scoped.liftRenaming (Fin.succ : Fin 0 → Fin 1))
        (rename (Scoped.liftRenaming (Fin.elim0 : Fin 0 → Fin 4)) id outer)) := by rfl

-- B participates but cannot see the outer parameter or its updates.
example : candidate 1 noneLive noneLive (unfold knows natTy outer) =
    unfold false natTy (candidate 1 (push true noneLive) (push false noneLive) outer) :=
  candidate_unfold knows natTy outer (by decide)

-- A chooses with B. C learns which branch was taken from B's label.
def notify (i : Fin 2) : Global 4 (Fin 2) 2 1 :=
  .choice (m := 0) ⟨1, 2, by decide⟩ (fun _ => i) (fun _ => natTy) (fun _ => .call 0 zero)

def select (next : Fin 2 → Global 4 (Fin 2) 2 1) : Global 4 (Fin 2) 1 1 :=
  .choice ⟨0, 1, by decide⟩ id (fun _ => natTy) next

def atC : Local 4 (Fin 2) 1 1 :=
  .choice (m := 1) .sum id (fun _ => natTy) fun i =>
    .choice (m := 0) (.act .receive 1) (fun _ => i) (fun _ => natTy) (fun _ => .call 0 none)

theorem projectC : Projects 2 noneLive noneLive (.loop knows natTy zero (select notify))
    (.loop false natTy none atC) := by
  refine ⟨rfl, .loop (.choice (fun _ _ e => e) ?_ ?_)⟩
  · exact fun _ _ _ ne => .recv fun _ _ => ne
  · exact fun _ => .choice (by intro i u _; omega) (by simp) (fun _ => .call)

example : Projects 2 noneLive noneLive (unfold knows natTy (select notify))
    (unfold false natTy atC) :=
  Projects.unfolded (p := knows) projectC

def mixed (i : Fin 2) : Global 4 (Fin 2) 2 1 :=
  if i = 0 then notify i else .stop

example (l : Local 4 (Fin 2) 1 1) :
    ¬ Projects 2 (push true noneLive) (push false noneLive) (select mixed) l := by
  intro h
  exact Projects.no_mixed (next := mixed) h (by decide) 0 1 (by decide) (by decide)

-- Source checks are independent of projectability. This checks an
-- outer jump using the old parameter under two loops and two payloads.
def nestedSource : Source 4 Bool where
  tree := .loop knows natTy zero outer
  formed := by
    refine .loop trivial (by decide) ⟨0, rfl⟩ ?_ ?_ ?_
    · intro r h; have e : r = 0 := by simpa [knows] using h
      subst r; decide
    · exact .intro (ty := natTy) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
    refine .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
      .loop trivial (by decide) ⟨2, rfl⟩ ?_ ?_ ?_
    · intro r h; have e : r = 2 := by simpa using h
      subst r; decide
    · exact .intro (ty := natTy) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
    refine .choice (by decide) (fun _ _ => trivial) ?_
    intro i
    split
    · refine .call (.intro (ty := natTy) (.add (.var 3 .int) (.int 1)) ?_)
      intro r h
      change knows r = true at h
      have e : r = 0 := by simpa [knows] using h
      subst r
      exact ⟨⟨⟨natTy, rfl, by decide⟩, trivial⟩, trivial, fun _ _ => rfl⟩
    · exact .call (.intro (ty := natTy) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩)

example : ¬ Forms [] Fin.elim0 (.loop knows natTy none outer) := by
  intro h
  cases h with | loop _ _ _ _ init _ => cases init

example : ¬ Forms [] Fin.elim0
    (.loop knows natTy zero (.call 0 zero) : Global 4 Bool 0 0) := by
  intro h
  cases h with | loop guard _ _ _ _ _ => exact guard

example {k} (Γ : World 4 (Fin k)) :
    ¬ ChecksArg Γ knows natTy (some ⟨.bool, .bool true⟩) := by
  intro h
  have := h.sort
  contradiction

example : ¬ Forms (k := 0) [] Fin.elim0 (.loop knows natTy zero
    (.choice (m := 0) ⟨0, 1, by decide⟩ (fun _ => true) (fun _ => natTy)
      (fun _ => .stop))) := by
  intro h
  cases h with | loop _ used _ _ _ _ => contradiction

example {k} (Γ : World 4 (Fin k)) (Δ : Params 4 k 1) :
    ¬ Forms Γ Δ (.call 0 none : Global 4 Bool k 1) := by
  intro h
  cases h with | call arg => cases arg

-- A known expression at A alone does not suffice for A and B.
example : ¬ ChecksArg (k := 1) (bindData [] knows natTy) (fun r => r == 0 || r == 1)
    natTy (some ⟨.int, .var 0 .int⟩) := by
  intro h
  cases h with
  | intro _ ok =>
    obtain ⟨ty, _, mem⟩ := (ok 1 rfl).reads
    simp [bindData, project, Entry.map, Knowledge.atRole, knows] at mem

def decision : Source 4 (Fin 2) where
  tree := .loop knows natTy zero (select notify)
  formed := by
    refine .loop trivial (by decide) ⟨0, rfl⟩ ?_ ?_ ?_
    · intro r h; have e : r = 0 := by simpa [knows] using h
      subst r; decide
    · exact .intro (ty := natTy) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩
    exact .choice (fun _ _ e => e) (fun _ _ => trivial) fun _ =>
      .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
        .call (.intro (ty := natTy) (.int 0) fun _ _ => ⟨trivial, trivial, fun _ _ => rfl⟩)

theorem decisionProjects : decision.Projectable := by
  intro r
  have roles : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases roles with rfl | rfl | rfl | rfl
  · refine ⟨_, rfl, .loop (.choice (fun _ _ e => e) ?_ ?_)⟩
    · intro e; contradiction
    · exact fun _ => .choice (by intro i j _; omega) (by intro _ i j ne; exact (ne (by omega)).elim)
        (fun _ => .call)
  · refine ⟨_, rfl, .loop (.choice (fun _ _ e => e) ?_ ?_)⟩
    · intro e; contradiction
    · exact fun _ => .choice (by intro i j _; omega) (by intro e; contradiction) (fun _ => .call)
  · exact ⟨_, projectC⟩
  · exact ⟨.stop, rfl, .stop⟩

example : ∃ (network : R → Local 4 (Fin 2) 0 0),
    (∀ r, Projects r Fin.elim0 Fin.elim0 decision.tree (network r)) ∧
    ∃ B, Silent.Bisimulation B ∧ B (erase decision.tree) (fun r => erase (network r)) :=
  Source.control_correspondence decisionProjects

-- The update under the inner loop still reads the original parameter
-- after substitution. The recursive type context is now empty.
example : Forms (bindData [] knows natTy) Fin.elim0 (unfold knows natTy outer) := by
  have ok : Forms [] Fin.elim0 (.loop knows natTy zero outer) := nestedSource.formed
  have empty : shift (Fin.elim0 : Params 4 0 0) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [← empty]
  exact ok.unfolded

-- Unlike graph reification, syntactic erasure keeps exactly the source
-- binder. The two notifications merge into one input with two back edges.
example : Basic.project 2 Fin.elim0 (erase decision.tree) =
    some (.mu (.branch (.receive, 1) 0 [.int] (.var 0)
      (.cons 1 [.int] (.var 0) .nil))) := by decide

end Mpst.Refinement.Recursive.Example
