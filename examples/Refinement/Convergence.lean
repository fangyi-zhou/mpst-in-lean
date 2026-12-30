import Mpst.Refinement

namespace Mpst.Refinement.Recursive.ConvergenceExample

-- The same peer B (1) notifies C (2) of choices made by A (0).
abbrev Label := Fin 2
abbrev E := Endpoint 3 Label
abbrev T (k) := Local 3 Label k 0

def ty {k} : Refinement (Fin k) := ⟨.int, .bool true⟩
def input {k} (l : Label) (next : T (k+1)) : T k :=
  .choice (m := 0) (.act .receive 1) (fun _ => l) (fun _ => ty) (fun _ => next)

def both : T 2 := .choice (m := 1) .sum id (fun _ => ty) fun i => input i .stop
def one : T 2 := .choice (m := 0) .sum (fun _ => 0) (fun _ => ty) fun _ => input 0 .stop

def branch (i : Label) : T 1 := input i (if i = 0 then both else .stop)
def first : T 0 := .choice (m := 1) .sum id (fun _ => ty) branch
def ctx : Ctx Nat := [(stamp (ty (k := 0))).entry .zero]
def X : E := .atType [] first
def Y : E := .atType ctx (branch 0)
def Z : E := .atType ctx (input 0 one)

private theorem input_good {k l} {x : T (k+1)} (ok : Good x) : Good (input l x) :=
  .choice (by intro i j _; omega) (by simp) fun _ => ok

theorem validX : X.Valid := by
  change Good first
  refine .choice (fun _ _ e => e) (fun _ _ _ ne => .recv fun _ _ => ne) ?_
  intro i
  apply input_good
  split
  · exact .choice (fun _ _ e => e) (fun _ _ _ ne => .recv fun _ _ => ne)
      fun _ => input_good .stop
  · exact .stop

theorem xy : Converges X Y := .meet (.cons (.sum 0) .refl) .refl

theorem validY : Y.Valid := Tau.valid (x := X) (.sum 0) validX

theorem validZ : Z.Valid := input_good (.choice (by intro i j _; omega)
  (by intro _ i j ne; exact (ne (by omega)).elim) fun _ => input_good .stop)

private theorem uniqueInput {k} (ctx : Ctx Nat) (l : Label) (next : T (k+1)) :
    UniqueMove .receive 1 l (stamp (ty (k := k))) (.atType ctx (input l next))
      (advance ctx .omega ty next) := by
  refine ⟨.act (m := 0) (ls := fun _ => l) (ty := fun _ => ty) (next := fun _ => next) 0, ?_⟩
  intro e q j b z h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem yz : Converges Y Z := by
  refine .visible (uniqueInput ctx 0 both) (uniqueInput ctx 0 one)
    (.meet (.cons (.sum 0) .refl) (.cons ⟨.sum 0, ?_⟩ .refl))
  intro z h
  cases h
  rfl

theorem noUnique {d p l a u} (h : UniqueMove d p l a X u) : False := by
  have red := h.only (.skip 0 (.act 0))
  have blue := h.only (.skip 1 (.act 0))
  exact (by decide : (0 : Label) ≠ 1) (red.2.2.1.symm.trans blue.2.2.1)

-- Y's and Z's unique initial input has different immediate successors.
-- After that input only Y can still receive label 1.
private theorem one_only {l a y} (v : Move .receive 1 l a (advance ctx .omega ty one) y) :
    (0 : Label) = l := by
  cases v with
  | skip i step => exact ((uniqueInput _ 0 .stop).only step).2.2.1

private theorem different : advance ctx .omega ty both ≠ advance ctx .omega ty one := by
  intro eq
  have extra : Move .receive 1 1 (stamp (ty (k := 3))) (advance ctx .omega ty both)
      (advance ((advance ctx .omega ty both).context ++ [(stamp (ty (k := 2))).entry .zero])
        .omega ty (.stop : T 4)) := by
    apply Move.skip (i := 1)
    exact (uniqueInput _ 1 .stop).move
  rw [eq] at extra
  exact (by decide : (0 : Label) ≠ 1) (one_only extra)

theorem not_included : ¬ Includes Y Z := by
  intro h
  have v := (h (uniqueInput ctx 0 one).move).1
  exact different ((uniqueInput ctx 0 both).move.deterministic validY v)

theorem not_xz : ¬ Converges X Z := by
  intro h
  cases h with
  | visible left _ _ => exact noUnique left
  | meet left right =>
    have v := silent_match left right (uniqueInput ctx 0 one).move
    have viaY : Move .receive 1 0 (stamp (ty (k := 1))) X (advance ctx .omega ty both) :=
      .skip 0 (uniqueInput ctx 0 both).move
    exact different (viaY.deterministic validX v)

theorem not_transitive :
    ¬ (∀ x y z : E, x.Valid → y.Valid → z.Valid → Ordered x → Ordered y → Ordered z →
        Converges x y → Converges y z → Converges x z) :=
  fun trans => not_xz (trans X Y Z validX validY validZ rfl rfl rfl xy yz)

-- Each comparison has compatible histories. Prefix agreement alone
-- cannot restore transitivity or force matching immediate successors.
theorem history : X.context <+: Y.context ∧ Y.context = Z.context ∧
    X.context <+: Z.context := ⟨⟨ctx, rfl⟩, rfl, ⟨ctx, rfl⟩⟩

theorem includes_xy : Includes X Y :=
  Tau.includes (x := X) (y := Y) (.sum 0) validX

-- Even a unique silent step on the right can reverse the direction
-- of the prefix comparison.
def delayed : E := .atType [] (.choice (m := 0) .sum (fun _ => 0)
  (fun _ => ty) (fun _ => branch 0) : T 0)

example : Converges Y delayed ∧ ¬ Y.context <+: delayed.context := by
  refine ⟨.meet .refl (.cons ⟨.sum 0, ?_⟩ .refl), ?_⟩
  · intro _ step; cases step; rfl
  · intro pre; exact Nat.not_succ_le_zero _ pre.length_le

def bc : Scoped.Channel (Fin 3) := ⟨1, 2, by decide⟩
def ab : Scoped.Channel (Fin 3) := ⟨0, 1, by decide⟩

-- A cursor whose projection onto C is exactly Z.
def gZ : Global 3 Label 1 0 :=
  .choice (m := 0) bc (fun _ => 0) (fun _ => ty) fun _ =>
    .choice (m := 0) ab (fun _ => 0) (fun _ => ty) fun _ =>
      .choice (m := 0) bc (fun _ => 0) (fun _ => ty) (fun _ => .stop)

def stateZ : State 3 Label :=
  .cursor (bindData [] (fun r => Loop.active r ab) ty) gZ

theorem soundZ : Sound stateZ := by
  refine .cursor ?_ rfl ?_
  · exact .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
      .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ =>
        .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ => .stop
  · simp [bindData]

theorem converges_without_relation : Converges Y Z ∧ ¬ Related 2 stateZ Y := by
  have pr : Projects 2 Fin.elim0 Fin.elim0 gZ (input 0 one) := ⟨rfl, validZ⟩
  exact ⟨yz, fun h => not_included ((Related.at_cursor pr).mp h).2⟩

-- The opposite direction already fails for ordinary external choices.
def wide : E := .atType [] (.choice (m := 1) (.act .receive 1) id
  (fun _ => ty) (fun _ => .stop) : T 0)
def narrow : E := .atType [] (input 0 .stop : T 0)

theorem wide_valid : wide.Valid :=
  .choice (fun _ _ e => e) (by simp) fun _ => .stop

theorem narrow_valid : narrow.Valid := input_good .stop

theorem wide_includes : Includes wide narrow := by
  intro d p l a z step
  cases step with
  | act i =>
    refine ⟨.act (m := 1) (ls := id) (ty := fun _ => ty) (next := fun _ => .stop) 0, ?_⟩
    intro b u other
    generalize eq : (0 : Label) = j at other
    cases other with
    | act j =>
      change (0 : Label) = j at eq
      subst j
      exact (uniqueInput [] 0 (.stop : T 1)).move

theorem wide_not_convergent : ¬ Converges wide narrow := by
  intro h
  cases h with
  | visible left _ _ =>
    have e := (left.only (.act 0)).2.2.1.symm.trans (left.only (.act 1)).2.2.1
    exact (by decide : (0 : Label) ≠ 1) e
  | meet left right =>
    cases left with
    | cons t _ => cases t
    | refl =>
      cases right with
      | cons t _ => cases t.1

def simple : Global 3 Label 0 0 :=
  .choice (m := 0) bc (fun _ => 0) (fun _ => ty) (fun _ => .stop)

theorem relation_without_convergence :
    Related 2 (.cursor [] simple) wide ∧ ¬ Converges wide narrow := by
  have pr : Projects 2 Fin.elim0 Fin.elim0 simple (input 0 .stop) :=
    ⟨rfl, input_good .stop⟩
  exact ⟨(Related.at_cursor pr).mpr ⟨List.prefix_refl _, wide_includes⟩, wide_not_convergent⟩

-- The widened input also satisfies the erased control component of
-- association. This is a state comparison, without a reachability claim.
theorem wide_control : Silent.Related 2 (erase simple) wide.control := by
  have h : Silent.Related (2 : Fin 3)
      (.end : Silent.Protocol (Fin 3) Label Base) .end := by
    have pr : Projects (2 : Fin 3) Fin.elim0 Fin.elim0 (.stop : Global 3 Label 0 0) .stop :=
      ⟨rfl, .stop⟩
    exact pr.silent.related
  apply Silent.Front.close
  refine .recv (.branch .branch) rfl ⟨?_, ?_, ?_⟩
  · intro _ _ _ sel
    obtain ⟨rfl, rfl, rfl⟩ := Silent.singleton sel
    exact ⟨_, .act .branch .here⟩
  · intro _ _ _ _ sel v
    obtain ⟨rfl, rfl, rfl⟩ := Silent.singleton sel
    obtain ⟨_, _, pick⟩ := v.at_act .branch
    have same := pick.unique .here (by decide)
    rw [same]
    exact h
  · intro _ _ _ _ _ v
    obtain ⟨eq, peer, _⟩ := v.at_act .branch
    exact ⟨eq, peer, nofun⟩

def exactLocals (r : Fin 3) : T 0 := candidate r Fin.elim0 Fin.elim0 simple

def widened (r : Fin 3) : E := if r = 2 then wide else .atType [] (exactLocals r)

theorem wide_associated : Associated (.cursor [] simple) widened := by
  have pr (r) : Projects r Fin.elim0 Fin.elim0 simple (exactLocals r) := by
    have roles : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases roles with rfl | rfl | rfl
    · exact ⟨rfl, .stop⟩
    · exact ⟨rfl, .choice (by intro i j _; omega) (by intro e; contradiction) fun _ => .stop⟩
    · exact ⟨rfl, input_good .stop⟩
  have formed : Forms [] Fin.elim0 simple :=
    .choice (by intro i j _; omega) (fun _ _ => trivial) fun _ => .stop
  refine ⟨.cursor formed rfl (by simp), ?_, ?_, ?_⟩
  · intro r; unfold widened; split <;> rfl
  · intro r
    by_cases eq : r = 2
    · subst r; exact wide_control
    · simp only [widened, eq, ↓reduceIte]; exact (pr r).silent.related
  · intro r
    by_cases eq : r = 2
    · subst r; exact relation_without_convergence.1
    · simp only [widened, eq, ↓reduceIte]
      exact .cursor (pr r) (Includes.refl _) (List.prefix_refl _) rfl

end Mpst.Refinement.Recursive.ConvergenceExample
