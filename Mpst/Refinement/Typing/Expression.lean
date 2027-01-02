import Mpst.Refinement.Typing.Context

namespace Mpst.Refinement

inductive Base where
  | int | bool
  deriving DecidableEq

abbrev Value : Base → Type
  | .int => Int
  | .bool => Bool

/-- X contains stable protocol identities. In a predicate, none is the
    distinguished value binder and some x denotes an ambient identity. -/
inductive Expr (X : Type) : Base → Type where
  | var (x : X) (b : Base) : Expr X b
  | int (v : Int) : Expr X .int
  | bool (v : Bool) : Expr X .bool
  | add : Expr X .int → Expr X .int → Expr X .int
  | lt : Expr X .int → Expr X .int → Expr X .bool
  | eq : Expr X b → Expr X b → Expr X .bool
  | and : Expr X .bool → Expr X .bool → Expr X .bool
  | neg : Expr X .bool → Expr X .bool
  deriving DecidableEq

abbrev Env (X : Type) := X → (b : Base) → Value b

variable {X Y : Type} {b : Base}

instance (b : Base) : DecidableEq (Value b) := by cases b <;> unfold Value <;> infer_instance

def Expr.eval (ρ : Env X) : {b : Base} → Expr X b → Value b
  | _, .var x b => ρ x b
  | _, .int v => v
  | _, .bool v => v
  | _, .add x y => (x.eval ρ : Int) + y.eval ρ
  | _, .lt x y => decide ((x.eval ρ : Int) < y.eval ρ)
  | _, .eq x y => decide (x.eval ρ = y.eval ρ)
  | _, .and x y => x.eval ρ && y.eval ρ
  | _, .neg x => !(x.eval ρ)

def Expr.All (P : X → Base → Prop) : {b : Base} → Expr X b → Prop
  | _, .var x b => P x b
  | _, .int _ | _, .bool _ => True
  | _, .add x y | _, .lt x y | _, .eq x y | _, .and x y => x.All P ∧ y.All P
  | _, .neg x => x.All P

theorem Expr.mono {P Q : X → Base → Prop} {e : Expr X b}
    (ok : e.All P) (le : ∀ x b, P x b → Q x b) : e.All Q := by
  induction e <;> simp only [All] at * <;> grind

theorem Expr.agree {P : X → Base → Prop} {ρ σ : Env X} {e : Expr X b}
    (ok : e.All P) (same : ∀ x b, P x b → ρ x b = σ x b) : e.eval ρ = e.eval σ := by
  induction e <;> simp only [All, eval] at * <;> grind

def Expr.rename (f : X → Y) : {b : Base} → Expr X b → Expr Y b
  | _, .var x b => .var (f x) b
  | _, .int v => .int v
  | _, .bool v => .bool v
  | _, .add x y => .add (x.rename f) (y.rename f)
  | _, .lt x y => .lt (x.rename f) (y.rename f)
  | _, .eq x y => .eq (x.rename f) (y.rename f)
  | _, .and x y => .and (x.rename f) (y.rename f)
  | _, .neg x => .neg (x.rename f)

theorem Expr.eval_rename (f : X → Y) (ρ : Env Y) (e : Expr X b) :
    (e.rename f).eval ρ = e.eval (fun x => ρ (f x)) := by
  induction e <;> simp_all [rename, eval] <;> rfl

structure Refinement (X : Type) where
  base : Base
  pred : Expr (Option X) .bool
  deriving DecidableEq

abbrev Ctx (X : Type) := LocalCtx X (Refinement X)

def bind (ρ : Env X) (v : Value b) : Env (Option X)
  | some x, s => ρ x s
  | none, s => if h : b = s then h ▸ v else
      match s with
      | .int => (0 : Int)
      | .bool => false

def Available (Γ : Ctx X) (x : X) (b : Base) :=
  ∃ t : Refinement X, t.base = b ∧ (⟨x, t, Mode.omega⟩ : Entry X (Refinement X) Mode) ∈ Γ

def ScopedPred (Γ : Ctx X) (b : Base) (p : Expr (Option X) .bool) :=
  p.All fun x s => match x with
    | none => b = s
    | some y => Available (unrestricted Γ) y s

def Models (ρ : Env X) (Γ : Ctx X) :=
  ∀ a ∈ Γ, a.ty.pred.eval (bind ρ (ρ a.name a.ty.base)) = true

/-- The selfified expression entails the target predicate under every model.
    All modes contribute assumptions, but only ω variables can be read. -/
structure Typed (Γ : Ctx X) (e : Expr X b) (p : Expr (Option X) .bool) : Prop where
  reads : e.All (Available Γ)
  wf : ScopedPred Γ b p
  valid : ∀ ρ, Models ρ Γ → p.eval (bind ρ (e.eval ρ)) = true

def exactType (e : Expr X b) : Expr (Option X) .bool := .eq (.var none b) (e.rename some)

theorem exact_iff (e : Expr X b) (ρ : Env X) (v : Value b) :
    (exactType e).eval (bind ρ v) = true ↔ v = e.eval ρ := by
  simp [exactType, Expr.eval, Expr.eval_rename, bind]
  rfl

variable {Γ Δ : Ctx X} {e : Expr X b} {p q : Expr (Option X) .bool}

theorem Expr.all_rename (f : X → Y) (P : Y → Base → Prop) (e : Expr X b) :
    (e.rename f).All P ↔ e.All (fun x => P (f x)) := by
  induction e <;> simp_all [rename, All]

theorem selfify (ok : e.All (Available Γ)) : Typed Γ e (exactType e) := by
  refine ⟨ok, ?_, fun ρ _ => (exact_iff e ρ _).mpr rfl⟩
  unfold ScopedPred exactType
  simp only [Expr.All, Expr.all_rename]
  refine ⟨trivial, Expr.mono ok ?_⟩
  rintro x s ⟨t, eq, mem⟩
  exact ⟨t, eq, List.mem_map.mpr ⟨_, mem, rfl⟩⟩

def Entails (Γ : Ctx X) (b : Base) (p q : Expr (Option X) .bool) :=
  ∀ ρ, Models ρ Γ → ∀ v : Value b, p.eval (bind ρ v) = true → q.eval (bind ρ v) = true

theorem Typed.sub (h : Typed Γ e p) (wf : ScopedPred Γ b q)
    (le : Entails Γ b p q) : Typed Γ e q :=
  ⟨h.reads, wf, fun ρ m => le ρ m _ (h.valid ρ m)⟩

theorem Typed.iff_exact :
    Typed Γ e p ↔ e.All (Available Γ) ∧ ScopedPred Γ b p ∧ Entails Γ b (exactType e) p := by
  constructor
  · intro h
    refine ⟨h.reads, h.wf, ?_⟩
    intro ρ m v eq
    rw [(exact_iff e ρ v).mp eq]
    exact h.valid ρ m
  · rintro ⟨ok, wf, le⟩
    exact (selfify ok).sub wf le

/-- Computation is independent of the valuation of irrelevant variables,
    including in an inconsistent context. -/
theorem Typed.independent (h : Typed Γ e p) {ρ σ : Env X}
    (same : ∀ x s, Available Γ x s → ρ x s = σ x s) : e.eval ρ = e.eval σ :=
  Expr.agree h.reads same

def Extends (Γ Δ : Ctx X) :=
  ∀ a ∈ Γ, ∃ m, ⟨a.name, a.ty, m⟩ ∈ Δ ∧ (a.mode = .omega → m = .omega)

theorem Typed.weaken (h : Typed Γ e p) (ext : Extends Γ Δ) : Typed Δ e p := by
  constructor
  · apply Expr.mono h.reads
    rintro x s ⟨t, eq, mem⟩
    obtain ⟨m, hm, lift⟩ := ext _ mem
    cases lift rfl
    exact ⟨t, eq, hm⟩
  · apply Expr.mono h.wf
    rintro (_ | x) s v
    · exact v
    · obtain ⟨t, eq, mem⟩ := v
      obtain ⟨a, ha, he⟩ := List.mem_map.mp mem
      obtain ⟨m, hm, _⟩ := ext a ha
      exact ⟨t, eq, List.mem_map.mpr ⟨_, hm, he⟩⟩
  · intro ρ models
    apply h.valid
    intro a ha
    obtain ⟨m, hm, _⟩ := ext a ha
    exact models ⟨a.name, a.ty, m⟩ hm

theorem Typed.append (h : Typed Γ e p) (a : Entry X (Refinement X) Mode) :
    Typed (Γ ++ [a]) e p :=
  h.weaken fun v mem => ⟨v.mode, List.mem_append_left _ mem, id⟩

theorem Typed.promote (h : Typed Γ e p) : Typed (unrestricted Γ) e p :=
  h.weaken fun _ mem => ⟨.omega, List.mem_map.mpr ⟨_, mem, rfl⟩, fun _ => rfl⟩

end Mpst.Refinement
