import Mpst.Refinement.Recursive.Syntax

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k d w t j : Nat} {L : Type}

def reveal (known : Bool) (a : Arg k) : Arg k := if known then a else none

/-- A candidate projection. Compatibility and mixed presence are checked
    separately. The two environments track participation and knowledge. -/
def candidate (r : Fin n) : {k d : Nat} → (Fin d → Bool) → (Fin d → Bool) →
    Global n L k d → Local n L k d
  | _, _, _, _, .stop => .stop
  | _, _, env, knows, .call i a =>
      if env i then .call i (reveal (knows i) a) else .stop
  | _, _, env, knows, .loop p ty a body =>
      if occurs r (push false env) body then
        .loop (p r) ty (reveal (p r) a) (candidate r (push true env) (push (p r) knows) body)
      else .stop
  | _, _, env, knows, .choice c ls ty next =>
      if occurs r env (.choice c ls ty next) then
        .choice (Loop.guard r c) ls ty (fun i => candidate r env knows (next i))
      else .stop

theorem candidate_rename (r : Fin n) (g : Global n L k d) (ρ : Fin k → Fin w)
    (θ : Fin d → Fin t) (env known : Fin d → Bool) (out facts : Fin t → Bool)
    (same : ∀ i, out (θ i) = env i) (know : ∀ i, facts (θ i) = known i) :
    candidate r out facts (rename ρ θ g) = rename ρ θ (candidate r env known g) := by
  induction g generalizing w t with
  | stop => rfl
  | call i a =>
    cases e : env i <;> cases h : known i <;> simp [rename, candidate, same, know, reveal, e, h, reArg]
  | loop p ty a body ih =>
    have agree (u : Bool) : ∀ i, push u out (liftRenaming θ i) = push u env i := by
      intro i; cases i using Fin.cases <;> simp [same]
    simp only [rename, candidate, occurs_rename r body _ _ _ _ (agree false)]
    split
    · simp only [rename]
      rw [ih _ _ _ (push (p r) known) _ (push (p r) facts) (agree true) (by intro i; cases i using Fin.cases <;> simp [know])]
      cases h : p r <;> rfl
    · rfl
  | choice c ls ty next ih =>
    have eq := occurs_rename r (.choice c ls ty next) ρ θ env out same
    simp only [rename] at eq
    simp only [rename, candidate, eq]
    split
    · simp only [rename, fun i => ih i (liftRenaming ρ) θ env known out facts same know]
    · rfl

abbrev LSub (n : Nat) (L : Type) := Sub (Silent.Guard (Fin n)) Bool L

structure Matches (r : Fin n) (env known : Fin d → Bool) (out facts : Fin t → Bool)
    (σ : GSub n L j d t) (δ : LSub n L j d t) : Prop where
  support : Supports r env out σ
  call : ∀ {w} (ρ : Fin j → Fin w) i a, candidate r out facts (σ ρ i a) =
    if env i then δ ρ i (reveal (known i) a) else .stop

variable {r : Fin n} {env known : Fin d → Bool} {out facts : Fin t → Bool}
  {σ : GSub n L j d t} {δ : LSub n L j d t}

theorem Matches.lifted (m : Matches r env known out facts σ δ) (u : Bool) :
    Matches r (push true env) (push u known) (push true out) (push u facts) (lift σ) (lift δ) := by
  refine ⟨Supports.lifted m.support true, ?_⟩
  intro w ρ i a
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change candidate r _ _ (rename id Fin.succ (σ ρ i a)) =
      if env i then rename id Fin.succ (δ ρ i (reveal (known i) a)) else .stop
    rw [candidate_rename r (σ ρ i a) id Fin.succ out facts (push true out) (push u facts)
      (fun _ => rfl) (fun _ => rfl), m.call]
    split <;> rfl

theorem candidate_inst (g : Global n L k d) (ρ : Fin j → Fin k)
    (m : Matches r env known out facts σ δ) :
    candidate r out facts (inst σ ρ g) = inst δ ρ (candidate r env known g) := by
  induction g generalizing t with
  | stop => rfl
  | call i a => simp only [inst, candidate, m.call]; split <;> rfl
  | loop p ty a body ih =>
    simp only [inst, candidate, occurs_inst r body _ _ _ _ (Supports.lifted m.support false)]
    split
    · simp only [inst, ih _ (m.lifted (p r))]
    · rfl
  | choice c ls ty next ih =>
    have eq := occurs_inst r (.choice c ls ty next) σ ρ env out m.support
    simp only [inst] at eq
    simp only [inst, candidate, eq]
    split
    · simp only [inst, fun i => ih i (Fin.succ ∘ ρ) m]
    · rfl

theorem restart_matches (p : Fin n → Bool) (ty : Refinement (Fin k))
    (body : Global n L (k+1) (d+1)) (live : occurs r (push false env) body = true) :
    Matches r (push true env) (push (p r) known) env known
      (restart p ty body)
      (restart (p r) ty (candidate r (push true env) (push (p r) known) body)) := by
  constructor
  · intro w ρ i a
    simpa only [live] using restart_support r body env p ty ρ i a
  · intro w ρ i a
    cases i using Fin.cases with
    | succ i => rfl
    | zero =>
      simp only [restart, Fin.cases_zero, push_zero, ↓reduceIte, candidate]
      rw [occurs_rename r body (liftRenaming ρ) id (push false env) (push false env)
        (fun _ => rfl), live]
      simp only [↓reduceIte]
      rw [candidate_rename r body (liftRenaming ρ) id (push true env) (push (p r) known)
        (push true env) (push (p r) known) (fun _ => rfl) (fun _ => rfl)]

theorem candidate_unfold (p : Fin n → Bool) (ty : Refinement (Fin k))
    (body : Global n L (k+1) (d+1)) (live : occurs r (push false env) body = true) :
    candidate r env known (unfold p ty body) =
      unfold (p r) ty (candidate r (push true env) (push (p r) known) body) :=
  candidate_inst body Fin.succ (restart_matches p ty body live)

theorem candidate_absent (g : Global n L k d) (h : occurs r env g = false) :
    candidate r env known g = .stop := by
  cases g <;> simp [candidate, h] <;> exact h

theorem absent_unfold (p : Fin n → Bool) (ty : Refinement (Fin k))
    (body : Global n L (k+1) (d+1)) (absent : occurs r (push false env) body = false) :
    candidate r env known (unfold p ty body) = .stop :=
  candidate_absent _ ((occurs_unfold r body env p ty none).trans absent)

end Mpst.Refinement.Recursive
