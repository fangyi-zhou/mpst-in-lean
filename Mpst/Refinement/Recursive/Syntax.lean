import Mpst.Refinement.Typing.Payload

namespace Mpst.Refinement.Recursive
open Scoped

/-- The sort is existential because distinct recursion variables can
    have different parameter sorts. Local irrelevant arguments are absent. -/
structure Argument (k : Nat) where
  base : Base
  term : Expr (Fin k) base

abbrev Arg (k : Nat) := Option (Argument k)

def reArg {k w : Nat} (ρ : Fin k → Fin w) (a : Arg k) : Arg w :=
  a.map fun e => ⟨e.base, e.term.rename ρ⟩

def reTy {k w : Nat} (ρ : Fin k → Fin w) (t : Refinement (Fin k)) : Refinement (Fin w) :=
  ⟨t.base, t.pred.rename (Option.map ρ)⟩

/-- The first index counts data binders, the second recursion binders.
    A branch binds one payload in its own continuation. A recursion binder
    introduces both a parameter and a type variable. -/
inductive Tree (C K L : Type) : Nat → Nat → Type where
  | stop : Tree C K L k d
  | call (i : Fin d) (update : Arg k) : Tree C K L k d
  | loop (knows : K) (inv : Refinement (Fin k)) (init : Arg k)
      (body : Tree C K L (k+1) (d+1)) : Tree C K L k d
  | choice {m : Nat} (peer : C) (label : Fin (m+1) → L)
      (ty : Fin (m+1) → Refinement (Fin k))
      (next : Fin (m+1) → Tree C K L (k+1) d) : Tree C K L k d

abbrev Global (n : Nat) (L : Type) := Tree (Channel (Fin n)) (Fin n → Bool) L
abbrev Local (n : Nat) (L : Type) := Tree (Silent.Guard (Fin n)) Bool L

variable {C K L : Type} {n k d w t j : Nat}

def push {α : Type} (a : α) (f : Fin d → α) : Fin (d+1) → α := Fin.cases a f

@[simp] theorem push_zero {α : Type} (a : α) (f : Fin d → α) : push a f 0 = a := rfl
@[simp] theorem push_succ {α : Type} (a : α) (f : Fin d → α) (i : Fin d) :
    push a f i.succ = f i := rfl

def rename : {k d w t : Nat} → (Fin k → Fin w) → (Fin d → Fin t) →
    Tree C K L k d → Tree C K L w t
  | _, _, _, _, _, _, .stop => .stop
  | _, _, _, _, ρ, θ, .call i a => .call (θ i) (reArg ρ a)
  | _, _, _, _, ρ, θ, .loop p ty a body =>
      .loop p (reTy ρ ty) (reArg ρ a) (rename (liftRenaming ρ) (liftRenaming θ) body)
  | _, _, _, _, ρ, θ, .choice c ls ty next =>
      .choice c ls (fun i => reTy ρ (ty i)) (fun i => rename (liftRenaming ρ) θ (next i))

/-- The replacement sees the call-site argument in its own scope. Only
    captured data from the binder's definition site is weakened by ρ. -/
abbrev Sub (C K L : Type) (j d t : Nat) :=
  ∀ {w : Nat}, (Fin j → Fin w) → Fin d → Arg w → Tree C K L w t

def lift (σ : Sub C K L j d t) : Sub C K L j (d+1) (t+1) :=
  fun ρ i a => Fin.cases (.call 0 a) (fun u => rename id Fin.succ (σ ρ u a)) i

def inst : {k d t : Nat} → Sub C K L j d t → (Fin j → Fin k) →
    Tree C K L k d → Tree C K L k t
  | _, _, _, _, _, .stop => .stop
  | _, _, _, σ, ρ, .call i a => σ ρ i a
  | _, _, _, σ, ρ, .loop p ty a body =>
      .loop p ty a (inst (lift σ) (Fin.succ ∘ ρ) body)
  | _, _, _, σ, ρ, .choice c ls ty next =>
      .choice c ls ty (fun i => inst σ (Fin.succ ∘ ρ) (next i))

def restart (p : K) (ty : Refinement (Fin k)) (body : Tree C K L (k+1) (d+1)) :
    Sub C K L k (d+1) d :=
  fun ρ i a => Fin.cases
    (.loop p (reTy ρ ty) a (rename (liftRenaming ρ) id body))
    (fun u => .call u a) i

def unfold (p : K) (ty : Refinement (Fin k)) (body : Tree C K L (k+1) (d+1)) :=
  inst (restart p ty body) Fin.succ body

/-- Compute participation at one role. A new binder starts with no
    contribution from its own back edge. Outer calls retain their support. -/
def occurs (r : Fin n) : {k d : Nat} → (Fin d → Bool) → Global n L k d → Bool
  | _, _, _, .stop => false
  | _, _, env, .call i _ => env i
  | _, _, env, .loop _ _ _ body => occurs r (push false env) body
  | _, _, env, .choice c _ _ next =>
      Loop.active r c || decide (∃ i, occurs r env (next i) = true)

theorem occurs_rename (r : Fin n) (g : Global n L k d) (ρ : Fin k → Fin w)
    (θ : Fin d → Fin t) (env : Fin d → Bool) (out : Fin t → Bool)
    (same : ∀ i, out (θ i) = env i) : occurs r out (rename ρ θ g) = occurs r env g := by
  induction g generalizing w t with
  | stop => rfl
  | call => exact same _
  | loop _ _ _ _ ih =>
    simp only [rename, occurs]
    apply ih
    intro i; cases i using Fin.cases <;> simp [same]
  | choice c ls ty next ih =>
    simp [rename, occurs, fun i => ih i (liftRenaming ρ) θ env out same]

abbrev GSub (n : Nat) (L : Type) := Sub (Channel (Fin n)) (Fin n → Bool) L

def Supports (r : Fin n) (env : Fin d → Bool) (out : Fin t → Bool)
    (σ : GSub n L j d t) :=
  ∀ {w} (ρ : Fin j → Fin w) i a, occurs r out (σ ρ i a) = env i

theorem Supports.lifted {r : Fin n} {env : Fin d → Bool} {out : Fin t → Bool}
    {σ : GSub n L j d t} (h : Supports r env out σ) (u : Bool) :
    Supports r (push u env) (push u out) (lift σ) := by
  intro w ρ i a
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    exact (occurs_rename r (σ ρ i a) id Fin.succ out (push u out) (fun _ => rfl)).trans
      (h ρ i a)

theorem occurs_inst (r : Fin n) (g : Global n L k d) (σ : GSub n L j d t)
    (ρ : Fin j → Fin k) (env : Fin d → Bool) (out : Fin t → Bool)
    (h : Supports r env out σ) : occurs r out (inst σ ρ g) = occurs r env g := by
  induction g generalizing t with
  | stop => rfl
  | call => exact h _ _ _
  | loop _ _ _ _ ih => exact ih _ _ _ _ (h.lifted false)
  | choice c ls ty next ih =>
    simp [inst, occurs, fun i => ih i σ (Fin.succ ∘ ρ) env out h]

theorem occurs_mono (r : Fin n) (g : Global n L k d) (env out : Fin d → Bool)
    (le : ∀ i, env i = true → out i = true) :
    occurs r env g = true → occurs r out g = true := by
  induction g with
  | stop => exact id
  | call => exact le _
  | loop _ _ _ _ ih =>
    apply ih
    intro i; cases i using Fin.cases <;> simp; exact le _
  | choice c ls ty next ih =>
    simp only [occurs, Bool.or_eq_true, decide_eq_true_eq]
    rintro (h | ⟨i, hi⟩)
    · exact .inl h
    · exact .inr ⟨i, ih i env out le hi⟩

theorem occurs_fixed (r : Fin n) (body : Global n L (k+1) (d+1)) (env : Fin d → Bool) :
    occurs r (push (occurs r (push false env) body) env) body = occurs r (push false env) body := by
  cases eq : occurs r (push false env) body with
  | false => exact eq
  | true =>
    apply occurs_mono r body (push false env) _ _ eq
    intro i; cases i using Fin.cases <;> simp

theorem restart_support (r : Fin n) (body : Global n L (k+1) (d+1)) (env : Fin d → Bool)
    (p : Fin n → Bool) (ty : Refinement (Fin k)) :
    Supports r (push (occurs r (push false env) body) env) env (restart p ty body) := by
  intro w ρ i a
  cases i using Fin.cases with
  | zero => exact occurs_rename r body (liftRenaming ρ) id _ _ (fun _ => rfl)
  | succ => rfl

theorem occurs_unfold (r : Fin n) (body : Global n L (k+1) (d+1)) (env : Fin d → Bool)
    (p : Fin n → Bool) (ty : Refinement (Fin k)) (init : Arg k) :
    occurs r env (unfold p ty body) = occurs r env (.loop p ty init body) :=
  (occurs_inst r body _ Fin.succ _ env (restart_support r body env p ty)).trans
    (occurs_fixed r body env)

end Mpst.Refinement.Recursive
