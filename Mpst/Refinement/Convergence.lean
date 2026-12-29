import Mpst.Refinement.RuntimeKnowledge

namespace Mpst.Refinement.Recursive

variable {n k : Nat} {L : Type} {d : Direction} {p : Fin n} {l : L} {a : Payload Nat}
  {x y z u : Endpoint n L}

/-- Figure 3.6 on fresh-level endpoints. This relation is used to
    compare local types. It does not schedule a sum independently. -/
inductive Tau : Endpoint n L → Endpoint n L → Prop where
  | sum {k m : Nat} {ctx ls ty} {next : Fin (m+1) → Local n L (k+1) 0} (i : Fin (m+1)) :
      Tau (.atType ctx (.choice .sum ls ty next)) (advance ctx .zero (ty i) (next i))
  | loop {k : Nat} {ctx u ty a} {body : Local n L (k+1) 1} :
      Tau (.atType ctx (.loop u ty a body))
        (advance ctx (if u then .omega else .zero) ty (unfold u ty body))

def UniqueTau (x y : Endpoint n L) := Tau x y ∧ ∀ ⦃z⦄, Tau x z → y = z

inductive Steps {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl {x : α} : Steps R x x
  | cons {x y z : α} : R x y → Steps R y z → Steps R x z

/-- Uniqueness concerns the whole visible action, independently of
    uniqueness of its successor. -/
structure UniqueMove (d : Direction) (p : Fin n) (l : L) (a : Payload Nat)
    (x y : Endpoint n L) : Prop where
  move : Move d p l a x y
  only : ∀ ⦃e q j b z⦄, Move e q j b x z → d = e ∧ p = q ∧ l = j ∧ a = b

/-- Definition 3.47. Both sides take a common trace of unique visible
    moves. The left then takes arbitrary silent steps, the right unique
    silent steps, to an identical endpoint including its context. -/
inductive Converges : Endpoint n L → Endpoint n L → Prop where
  | meet {x y z : Endpoint n L} : Steps Tau x z → Steps UniqueTau y z → Converges x y
  | visible {x y u v : Endpoint n L} {d : Direction} {p : Fin n} {l : L} {a : Payload Nat} :
      UniqueMove d p l a x u → UniqueMove d p l a y v → Converges u v → Converges x y

theorem Converges.refl (x : Endpoint n L) : Converges x x := .meet .refl .refl

theorem Tau.pre (h : Tau x y) (v : Move d p l a y z) : Move d p l a x z := by
  cases h with
  | sum i => exact .skip i v
  | loop => exact .loop v

theorem Steps.pre (h : Steps Tau x y) (v : Move d p l a y z) : Move d p l a x z := by
  induction h with
  | refl => exact v
  | cons t _ ih => exact t.pre (ih v)

theorem UniqueTau.strip (h : UniqueTau x y) (v : Move d p l a x z) : Move d p l a y z := by
  cases v with
  | act => cases h.1
  | skip i step => rw [h.2 (.sum i)]; exact step
  | loop step => rw [h.2 .loop]; exact step

theorem Steps.strip (h : Steps UniqueTau x y) (v : Move d p l a x z) : Move d p l a y z := by
  induction h with
  | refl => exact v
  | cons t _ ih => exact ih (UniqueTau.strip t v)

/-- The empty common trace gives exactly the same visible successor. -/
theorem silent_match (left : Steps Tau x u) (right : Steps UniqueTau y u)
    (v : Move d p l a y z) : Move d p l a x z :=
  left.pre (right.strip v)

def Endpoint.Valid : Endpoint n L → Prop
  | .atType _ t => Good t

theorem Move.deterministic (v : Move d p l a x y) (ok : x.Valid)
    (other : Move d p l a x z) : y = z := by
  induction v generalizing z with
  | @act k m ctx d p ls ty next i =>
    cases ok with
    | choice dist _ _ =>
      generalize hl : ls i = label at other
      generalize ha : stamp (ty i) = payload at other
      cases other with
      | act j => obtain rfl := dist i j hl; rfl
  | skip i step ih =>
    cases ok with
    | choice _ apart all =>
      cases other with
      | skip j v =>
        by_cases eq : i = j
        · subst j; exact ih (all i) v
        · exact (((apart rfl i j eq).silent step.control v.control).2.2.2 rfl).elim
  | loop _ ih =>
    cases ok with
    | loop h =>
      cases other with | loop step => exact ih (h.unfolded _ _) step

theorem Converges.simulation (h : Converges x y) (ok : y.Valid)
    (v : Move d p l a y z) : ∃ u, Move d p l a x u ∧ Converges u z := by
  cases h with
  | meet left right => exact ⟨_, silent_match left right v, .refl _⟩
  | visible left right rest =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := right.only v
    rw [← right.move.deterministic ok v]
    exact ⟨_, left.move, rest⟩


theorem Tau.valid (h : Tau x y) (ok : x.Valid) : y.Valid := by
  cases h with
  | sum i => cases ok with | choice _ _ all => exact all i
  | loop => cases ok with | loop h => exact h.unfolded _ _

theorem Tau.includes (h : Tau x y) (ok : x.Valid) : Includes x y := by
  cases h with
  | sum i =>
    cases ok with
    | choice _ apart _ => exact Includes.branch (apart rfl) i
  | loop => exact Includes.loop

theorem Steps.includes (h : Steps Tau x y) (ok : x.Valid) : Includes x y := by
  induction h with
  | refl => exact Includes.refl _
  | cons t _ ih => exact Includes.trans (t.includes ok) (ih (t.valid ok))

/-- On the empty common trace, convergence implies the offer inclusion
    used by the recursive correspondence proof. -/
theorem silent_includes (left : Steps Tau x u) (right : Steps UniqueTau y u)
    (ok : x.Valid) : Includes x y := by
  apply Includes.trans (left.includes ok)
  intro d p l a z v
  refine ⟨right.strip v, ?_⟩
  intro b w move
  clear left ok v
  induction right with
  | refl => exact move
  | cons h _ ih => exact h.1.pre (ih move)

end Mpst.Refinement.Recursive
