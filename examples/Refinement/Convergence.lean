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

end Mpst.Refinement.Recursive.ConvergenceExample
