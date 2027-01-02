import Mpst.Refinement.Runtime.Knowledge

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


/-- A finite frontier gives a symbolic move with all intervening
    context extensions, including the ones for irrelevant parameters. -/
theorem Ready.move {b : Nat} {t : Local n L k 0} (h : Ready b t) (ctx : Ctx Nat) :
    ∃ d p l a y, Move d p l a (.atType ctx t) y := by
  induction b generalizing k ctx with
  | zero => cases h
  | succ b ih =>
    cases h with
    | act => exact ⟨_, _, _, _, _, .act 0⟩
    | @skip _ _ _ _ ls ty next all =>
      obtain ⟨_, _, _, _, _, step⟩ := ih (all 0) (ctx ++ [(stamp (ty 0)).entry .zero])
      exact ⟨_, _, _, _, _, .skip 0 step⟩
    | @loop _ _ _ p ty a body inner =>
      have ready : Ready b (unfold p ty body) := inner.subst _ _
      obtain ⟨_, _, _, _, _, step⟩ := ih ready
        (ctx ++ [(stamp ty).entry (if p then .omega else .zero)])
      exact ⟨_, _, _, _, _, .loop step⟩

/-- A choice between different silent alternatives would give two
    disjoint visible offers. So a unique visible action forces any
    leading silent step to be unique too. -/
theorem UniqueMove.tau (h : UniqueMove d p l a x y) (ok : x.Valid)
    (step : Tau x z) : UniqueTau x z := by
  refine ⟨step, ?_⟩
  intro u other
  cases step with
  | loop => cases other; rfl
  | @sum k m ctx ls ty next i =>
    cases other with
    | sum j =>
      by_cases eq : i = j
      · subst j; rfl
      cases ok with
      | choice _ apart _ =>
        have c := apart rfl i j eq
        obtain ⟨_, left⟩ := c.ready
        obtain ⟨_, right⟩ := (apart rfl j i (Ne.symm eq)).ready
        obtain ⟨_, _, _, _, _, v⟩ := left.move (ctx ++ [(stamp (ty i)).entry .zero])
        obtain ⟨_, _, _, _, _, w⟩ := right.move (ctx ++ [(stamp (ty j)).entry .zero])
        have first := h.only (.skip i v)
        have second := h.only (.skip j w)
        exact ((c.silent v.control w.control).2.2.2
          (first.2.2.1.symm.trans second.2.2.1)).elim

theorem UniqueMove.strip (h : UniqueMove d p l a x y) (ok : x.Valid)
    (step : Tau x z) : UniqueMove d p l a z y :=
  ⟨UniqueTau.strip (h.tau ok step) h.move, fun _ _ _ _ _ v => h.only (step.pre v)⟩

theorem Steps.snoc {α : Type} {R : α → α → Prop} {a b c : α}
    (h : Steps R a b) (last : R b c) : Steps R a c := by
  induction h with
  | refl => exact .cons last .refl
  | cons t _ ih => exact .cons t (ih last)

/-- The composition needed for the bystander case of G-Pfx in
    semantics/global-to-local.tex. General transitivity is false. -/
theorem Converges.post_tau (h : Converges x y) (ok : y.Valid) (step : Tau y z) :
    Converges x z := by
  cases h with
  | meet left right =>
    cases right with
    | refl => exact .meet (left.snoc step) .refl
    | cons first rest =>
      rw [← first.2 step]
      exact .meet left rest
  | visible left right rest => exact .visible left (right.strip ok step) rest

theorem Converges.post_silent (h : Converges x y) (ok : y.Valid) (path : Steps Tau y z) :
    Converges x z := by
  induction path with
  | refl => exact h
  | cons step _ ih => exact ih (h.post_tau ok step) (step.valid ok)


/-- A participating bystander stays still while the global choice
    commits. Its new projection includes the chosen irrelevant payload
    in the projected world. -/
theorem Converges.bystander {m : Nat} {Γ : World n (Fin k)} {r : Fin n}
    {c : Scoped.Channel (Fin n)} {ls : Fin (m+1) → L} {ty}
    {next : Fin (m+1) → Global n L (k+1) 0} {u : Local n L k 0}
    (proj : Projects r Fin.elim0 Fin.elim0 (.choice c ls ty next) u)
    (conv : Converges x (.atType (project r (State.cursor Γ (.choice c ls ty next)).world) u))
    (idle : Silent.Outside r c) (i : Fin (m+1)) (live : occurs r Fin.elim0 (next i) = true) :
    ∃ v, Projects r Fin.elim0 Fin.elim0 (next i) v ∧
      Converges x (.atType (project r (after Γ c (ty i) (next i)).world) v) := by
  have present : occurs r Fin.elim0 (.choice c ls ty next) = true := by
    simp only [occurs, Bool.or_eq_true, decide_eq_true_eq]
    exact .inr ⟨i, live⟩
  have guard : Loop.guard r c = .sum := by simp [Loop.guard, idle.1, idle.2]
  obtain ⟨rfl, good⟩ := proj
  simp only [candidate, present, ↓reduceIte, guard] at good conv
  have valid := good
  cases good with
  | choice _ _ all =>
    refine ⟨_, ⟨rfl, all i⟩, ?_⟩
    unfold after
    rw [← project_bind (r := r) (g := .choice c ls ty next) (Γ := Γ) rfl
      (fun r => Loop.active r c) (ty i) (next i) (mode := .zero)
      (by simp [Loop.active, idle.1, idle.2])]
    exact conv.post_tau valid (.sum i)

theorem Tau.context (h : Tau x y) : x.context <+: y.context := by
  cases h <;> exact List.prefix_append _ _

theorem Move.context (h : Move d p l a x y) : x.context <+: y.context := by
  obtain ⟨extra, eq⟩ := h.records
  rw [eq, List.append_assoc]
  exact List.prefix_append _ _

private theorem steps_context {R : Endpoint n L → Endpoint n L → Prop}
    (h : Steps R x y) (sub : ∀ ⦃v w⦄, R v w → Tau v w) : x.context <+: y.context := by
  induction h with
  | refl => exact List.prefix_refl _
  | cons step _ ih => exact (sub step).context.trans ih

/-- Both histories extend to the common endpoint. Convergence itself
    does not prescribe which one is shorter. -/
theorem Converges.common (h : Converges x y) :
    ∃ z : Endpoint n L, x.context <+: z.context ∧ y.context <+: z.context := by
  induction h with
  | meet left right =>
    exact ⟨_, steps_context left (fun _ _ t => t), steps_context right (fun _ _ t => t.1)⟩
  | visible l r _ ih =>
    obtain ⟨z, a, b⟩ := ih
    exact ⟨z, l.move.context.trans a, r.move.context.trans b⟩

theorem Converges.prefix_iff (h : Converges x y) :
    x.context <+: y.context ↔ x.context.length ≤ y.context.length := by
  obtain ⟨_, left, right⟩ := h.common
  refine ⟨List.IsPrefix.length_le, fun le => ?_⟩
  rcases List.prefix_or_prefix_of_prefix left right with pre | pre
  · exact pre
  · rw [pre.eq_of_length (Nat.le_antisymm pre.length_le le)]
    exact List.prefix_refl _

/-- At a cursor the symbolic part of association checks inclusion
    against the exact endpoint in the projected context. -/
theorem Related.at_cursor {Γ : World n (Fin k)} {g : Global n L k 0}
    {r : Fin n} {t : Local n L k 0} (proj : Projects r Fin.elim0 Fin.elim0 g t) :
    Related r (.cursor Γ g) x ↔
      x.context <+: project r (State.cursor Γ g).world ∧
      Includes x (.atType (project r (State.cursor Γ g).world) t) := by
  constructor
  · intro h
    cases h with
    | cursor pr inc pre eq =>
      rw [← eq, ← proj.1, pr.1]
      exact ⟨pre, inc⟩
  · rintro ⟨pre, inc⟩
    exact .cursor proj inc pre rfl

end Mpst.Refinement.Recursive
