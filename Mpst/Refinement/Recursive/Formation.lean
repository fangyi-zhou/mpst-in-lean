import Mpst.Refinement.Recursive.Compatibility

namespace Mpst.Refinement.Recursive

variable {n k d : Nat} {L : Type}

/-- Each recursive definition must start with communication. Together
    with the thesis ban on adjacent binders, this guards every back edge. -/
def StartsWithMessage : Global n L k d → Prop
  | .choice .. => True
  | _ => False

/-- Check for uses of this binder only, even below nested loops. -/
def uses : {k d : Nat} → Global n L k d → Fin d → Bool
  | _, _, .stop, _ => false
  | _, _, .call i _, j => i == j
  | _, _, .loop _ _ _ body, j => uses body j.succ
  | _, _, .choice _ _ _ next, j => decide (∃ i, uses (next i) j = true)

structure Param (n k : Nat) where
  knows : Fin n → Bool
  ty : Refinement (Fin k)
  live : Fin n → Bool

abbrev Params (n k d : Nat) := Fin d → Param n k

def shift (Δ : Params n k d) : Params n (k+1) d :=
  fun i => { Δ i with ty := reTy Fin.succ (Δ i).ty }

def bindData (Γ : World n (Fin k)) (p : Fin n → Bool) (ty : Refinement (Fin k)) :
    World n (Fin (k+1)) :=
  Γ.map (fun a => ⟨a.name.succ, reTy Fin.succ a.ty, a.mode⟩) ++
    [⟨0, reTy Fin.succ ty, ⟨p, .actual⟩⟩]

def support (Δ : Params n k d) (body : Global n L (k+1) (d+1)) (r : Fin n) :=
  occurs r (push false (fun i => (Δ i).live r)) body

def enter (Δ : Params n k d) (p : Fin n → Bool) (ty : Refinement (Fin k))
    (body : Global n L (k+1) (d+1)) : Params n (k+1) (d+1) :=
  push ⟨p, reTy Fin.succ ty, support Δ body⟩ (shift Δ)

/-- Only a present argument with the prescribed base sort can inhabit
    this judgement. Every knower must also establish its refinement. -/
inductive ChecksArg (Γ : World n (Fin k)) (p : Fin n → Bool) (ty : Refinement (Fin k)) :
    Arg k → Prop where
  | intro (e : Expr (Fin k) ty.base)
      (typed : ∀ r, p r = true → Typed (project r Γ) e ty.pred) :
      ChecksArg Γ p ty (some ⟨ty.base, e⟩)

theorem ChecksArg.sort {Γ : World n (Fin k)} {p ty a} (h : ChecksArg Γ p ty a) :
    a.map Argument.base = some ty.base := by cases h; rfl

/-- Source formation. Raw trees also represent intermediate substitutions
    and irrelevant local arguments, which need not be source syntax. -/
inductive Forms : {k d : Nat} → World n (Fin k) → Params n k d → Global n L k d → Prop where
  | stop {k d : Nat} {Γ : World n (Fin k)} {Δ : Params n k d} : Forms Γ Δ .stop
  | call {k d : Nat} {Γ : World n (Fin k)} {Δ : Params n k d} {i a} :
      ChecksArg Γ (Δ i).knows (Δ i).ty a → Forms Γ Δ (.call i a)
  | loop {k d : Nat} {Γ : World n (Fin k)} {Δ : Params n k d} {p : Fin n → Bool} {ty a}
      {body : Global n L (k+1) (d+1)}
      (guarded : StartsWithMessage body) (used : uses body 0 = true)
      (nonempty : ∃ r, p r = true) (participate : ∀ r, p r = true → support Δ body r = true)
      (init : ChecksArg Γ p ty a)
      (inner : Forms (bindData Γ p ty) (enter Δ p ty body) body) :
      Forms Γ Δ (.loop p ty a body)
  | choice {k d m : Nat} {Γ : World n (Fin k)} {Δ : Params n k d}
      {c : Scoped.Channel (Fin n)} {ls : Fin (m+1) → L} {ty : Fin (m+1) → Refinement (Fin k)}
      {next : Fin (m+1) → Global n L (k+1) d}
      (distinct : ∀ i j, ls i = ls j → i = j)
      (scopeOk : ∀ i r, ScopedPred (project r Γ) (ty i).base (ty i).pred)
      (branches : ∀ i, Forms (bindData Γ (fun r => Loop.active r c) (ty i)) (shift Δ) (next i)) :
      Forms Γ Δ (.choice c ls ty next)

structure Source (n : Nat) (L : Type) where
  tree : Global n L 0 0
  formed : Forms [] Fin.elim0 tree

def Source.Projectable (g : Source n L) :=
  ∀ r, ∃ x, Projects r Fin.elim0 Fin.elim0 g.tree x

end Mpst.Refinement.Recursive
