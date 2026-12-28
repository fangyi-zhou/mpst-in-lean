namespace Mpst.Refinement

/-- Chapter 3 distinguishes irreversible irrelevance from pending knowledge. -/
inductive Mode where
  | zero | pending | omega
  deriving DecidableEq, Repr

inductive Phase where
  | pending | actual
  deriving DecidableEq, Repr

structure Knowledge (n : Nat) where
  knows : Fin n → Bool
  phase : Phase

structure Entry (X T M : Type) where
  name : X
  ty : T
  mode : M
  deriving DecidableEq

abbrev Context (X T M : Type) := List (Entry X T M)
abbrev GlobalCtx (n : Nat) (X T : Type) := Context X T (Knowledge n)
abbrev LocalCtx (X T : Type) := Context X T Mode

variable {n : Nat} {X T M N : Type}

def Knowledge.atRole (r : Fin n) (k : Knowledge n) : Mode :=
  if k.knows r then
    match k.phase with
    | .pending => .pending
    | .actual => .omega
  else .zero

def Knowledge.promote (k : Knowledge n) := { k with phase := .actual }

def Entry.map (f : M → N) (e : Entry X T M) : Entry X T N := ⟨e.name, e.ty, f e.mode⟩

def project (r : Fin n) (Γ : GlobalCtx n X T) : LocalCtx X T :=
  Γ.map (Entry.map (Knowledge.atRole r))

def promote (Γ : GlobalCtx n X T) := Γ.map (Entry.map Knowledge.promote)
def unrestricted (ctx : LocalCtx X T) := ctx.map (Entry.map fun _ => Mode.omega)

class Upgrade (M : Type) where
  allows : M → M → Bool

instance : Upgrade Mode where
  allows old new := old == new || (old == .pending && new == .omega)

instance : Upgrade (Knowledge n) where
  allows old new := decide (∀ r, old.knows r = new.knows r) &&
    (old.phase == new.phase || new.phase == .actual)

variable [DecidableEq X] [DecidableEq T] [Upgrade M] [Upgrade N]

/-- Fresh entries append. Repeated bindings preserve order and type.
    Failure is observable, including a downgrade of an actual entry. -/
def expand (e : Entry X T M) : Context X T M → Option (Context X T M)
  | [] => some [e]
  | a :: rest =>
    if a.name = e.name then
      if a.ty = e.ty ∧ Upgrade.allows a.mode e.mode then some (e :: rest) else none
    else (expand e rest).map (a :: ·)

variable {Γ Δ : Context X T M} {e : Entry X T M}

theorem expand_map (f : M → N)
    (pres : ∀ a b, Upgrade.allows a b → Upgrade.allows (f a) (f b))
    (ok : expand e Γ = some Δ) :
    expand (e.map f) (Γ.map (Entry.map f)) = some (Δ.map (Entry.map f)) := by
  induction Γ generalizing Δ with
  | nil => simp [expand] at ok; subst Δ; rfl
  | cons a rest ih =>
    by_cases h : a.name = e.name
    · simp [expand, h] at ok
      obtain ⟨⟨ht, hm⟩, rfl⟩ := ok
      simp [expand, Entry.map, h, ht, pres _ _ hm]
    · simp [expand, h] at ok
      obtain ⟨t, ht, rfl⟩ := ok
      simp [expand, Entry.map, h]
      exact ih ht

theorem expand_lookup (ok : expand e Γ = some Δ) :
    Δ.find? (fun a => decide (a.name = e.name)) = some e := by
  induction Γ generalizing Δ with
  | nil => simp [expand] at ok; subst Δ; simp
  | cons a rest ih =>
    by_cases h : a.name = e.name
    · simp [expand, h] at ok
      obtain ⟨_, rfl⟩ := ok
      simp
    · simp [expand, h] at ok
      obtain ⟨_, ht, rfl⟩ := ok
      simp [h, ih ht]

theorem expand_fresh (fresh : ∀ a ∈ Γ, a.name ≠ e.name) :
    expand e Γ = some (Γ ++ [e]) := by
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forall_mem_cons] at fresh
    simp [expand, fresh.1, ih fresh.2]

theorem expand_other (ok : expand e Γ = some Δ) {x : X} (ne : x ≠ e.name) :
    Δ.find? (fun a => decide (a.name = x)) = Γ.find? (fun a => decide (a.name = x)) := by
  induction Γ generalizing Δ with
  | nil => simp [expand] at ok; subst Δ; simp [Ne.symm ne]
  | cons a rest ih =>
    by_cases h : a.name = e.name
    · simp [expand, h] at ok
      obtain ⟨_, rfl⟩ := ok
      simp [h, Ne.symm ne]
    · simp [expand, h] at ok
      obtain ⟨_, ht, rfl⟩ := ok
      simp [List.find?_cons, ih ht]

variable {G H : GlobalCtx n X T} {b : Entry X T (Knowledge n)}

theorem project_expand (r : Fin n) (ok : expand b G = some H) :
    expand (b.map (Knowledge.atRole r)) (project r G) = some (project r H) := by
  apply expand_map _ _ ok
  rintro ⟨p, a⟩ ⟨q, c⟩ h
  simp [Upgrade.allows] at h
  obtain ⟨he, h⟩ := h
  have := funext he
  subst q
  cases a <;> cases c <;> cases eq : p r <;>
    simp_all [Knowledge.atRole, Upgrade.allows]

theorem promote_expand (ok : expand b G = some H) :
    expand (b.map Knowledge.promote) (promote G) = some (promote H) := by
  apply expand_map _ _ ok
  intro a c h
  simp [Upgrade.allows, Knowledge.promote] at *
  exact decide_eq_true h.1

end Mpst.Refinement
