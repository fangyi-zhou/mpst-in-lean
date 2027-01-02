import Mpst.Refinement.Finite.Bindings

namespace Mpst.Refinement
open Scoped Silent

variable {n : Nat} {L X : Type}

def roleMode : Guard (Fin n) → Mode
  | .act .. => .omega
  | .sum => .zero

/-- Every path binds fresh identities. The test includes the silent paths
    even though only visible rendezvous advance configurations. -/
inductive Clean : Ctx X → LType n L X → Prop where
  | stop : Term.Exposes x .end → Clean Γ x
  | branch : Exposed x d ts →
      (∀ {k s y}, Branches.Selects k s y ts →
        ∃ b, s = [b] ∧ ∀ a ∈ Γ, a.name ≠ b.name) →
      (∀ {k b y}, Branches.Selects k [b] y ts →
        Clean (Γ ++ [b.entry (roleMode d)]) y) → Clean Γ x

variable {g : GType n L X} {x y : LType n L X} {Γ Δ : Ctx X} {r : Fin n}
  {d : Guard (Fin n)} {ts : Options (Fin n) L (Payload X)}

theorem Exposed.same {d' ts'} (e : Exposed x d ts) (f : Exposed x d' ts') :
    d = d' ∧ ts = ts' := by
  cases e with | head a =>
    cases f with | head b =>
      cases a.unique b
      exact ⟨rfl, rfl⟩

theorem project_clean (ok : Form g) (pr : Projects r g x)
    (free : ∀ {b c}, Uses b c g → ∀ a ∈ Γ, a.name ≠ b.name) : Clean Γ x := by
  obtain ⟨P, start, closed⟩ := pr
  have t := closed start
  clear start
  induction ok generalizing x Γ with
  | stop e =>
    cases t with
    | absent _ f => exact .stop f
    | send hd _ _ _ | recv hd _ _ _ | skip hd _ _ _ _ _ =>
      cases hd with | branch f => cases e.unique f
  | branch hd nd fresh _ ih =>
    cases t with
    | absent _ f => exact .stop f
    | send h _ e a | recv h _ e a =>
      obtain ⟨rfl, rfl⟩ := h.unique hd
      refine .branch e ?_ ?_
      · intro _ _ _ sel
        obtain ⟨_, j⟩ := a.origin sel
        obtain ⟨b, rfl, _⟩ := fresh j
        exact ⟨_, rfl, free (.here hd j)⟩
      · intro k b y sel
        obtain ⟨_, j⟩ := a.origin sel
        obtain ⟨_, pick, child⟩ := a.project j
        cases pick.unique sel a.localLabels
        obtain ⟨_, eq, no⟩ := fresh j
        cases eq
        apply ih j _ (closed child)
        intro _ _ use a mem
        rcases List.mem_append.mp mem with old | new
        · exact free (.later hd j use) a old
        · obtain rfl := List.mem_singleton.mp new
          exact Ne.symm (no use)
    | skip h _ e _ a next =>
      obtain ⟨rfl, rfl⟩ := h.unique hd
      refine .branch e ?_ ?_
      · intro _ _ _ sel
        obtain ⟨_, j⟩ := a.origin sel
        obtain ⟨b, rfl, _⟩ := fresh j
        exact ⟨_, rfl, free (.here hd j)⟩
      · intro k b y sel
        obtain ⟨_, j⟩ := a.origin sel
        obtain ⟨_, eq, no⟩ := fresh j
        cases eq
        apply ih j _ (next j sel)
        intro _ _ use a mem
        rcases List.mem_append.mp mem with old | new
        · exact free (.later hd j use) a old
        · obtain rfl := List.mem_singleton.mp new
          exact Ne.symm (no use)

variable [DecidableEq X]

theorem Clean.expandAt (ok : Clean Γ x) (e : Exposed x d ts)
    {k s} (sel : Branches.Selects k s y ts) :
    ∃ b Θ, s = [b] ∧ expand (b.entry (roleMode d)) Γ = some Θ ∧ Clean Θ y := by
  cases ok with
  | stop h => cases e with | head f => cases h.unique f
  | branch f fresh next =>
    obtain ⟨rfl, rfl⟩ := Exposed.same e f
    obtain ⟨b, rfl, no⟩ := fresh sel
    exact ⟨_, _, rfl, expand_fresh no, next sel⟩

theorem lift_local {dir p k s} (v : Visible dir p k s x y) (ok : Clean Γ x) :
    ∃ Δ, LocalStep dir p k s (Γ, x) (Δ, y) := by
  induction v generalizing Γ with
  | act e sel =>
    obtain ⟨b, _, eq, ex, _⟩ := ok.expandAt (.head e) sel
    subst s
    exact ⟨_, .act (.head e) rfl sel ex⟩
  | pre t _ ih =>
    cases t with
    | skip e sel =>
      obtain ⟨b, _, eq, ex, next⟩ := ok.expandAt (.head e) sel
      subst_vars
      obtain ⟨_, move⟩ := ih next
      exact ⟨_, .pre (.head e) sel ex move⟩

theorem LocalStep.clean {dir p k s} (v : LocalStep dir p k s (Γ, x) (Δ, y))
    (ok : Clean Γ x) : Clean Δ y := by
  generalize h : (Γ, x) = before at v
  generalize h' : (Δ, y) = after at v
  induction v generalizing Γ x Δ y with
  | act e _ sel ex =>
    cases h; cases h'
    obtain ⟨_, _, eq, actual, next⟩ := ok.expandAt e sel
    cases eq
    simp only [roleMode, ex] at actual
    cases actual
    exact next
  | pre e sel ex _ ih =>
    cases h; cases h'
    obtain ⟨_, _, eq, actual, next⟩ := ok.expandAt e sel
    cases eq
    simp only [roleMode, ex] at actual
    cases actual
    exact ih next rfl rfl

end Mpst.Refinement
