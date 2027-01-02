import Mpst.Refinement.Runtime.Correspondence

namespace Mpst.Refinement.Recursive

variable {n k m : Nat} {L : Type} {r : Fin n} {s t : State n L}
  {x y : Endpoint n L} {u v : Network n L} {e : Event n L}

/-- The head is either terminal or able to communicate. Formation
    guarantees a leading message after one unfolding. -/
theorem Sound.progress (h : Sound s) (live : ¬ Scoped.Term.Exposes s.control .end) :
    ∃ e t, Step e s t := by
  cases h with
  | hold => exact ⟨_, _, .resume⟩
  | @cursor k Γ g ok _ _ =>
    cases g with
    | stop => exact (live .end).elim
    | call i => exact Fin.elim0 i
    | choice => exact ⟨_, _, .select 0⟩
    | loop p ty a body =>
      cases ok with
      | loop guard _ _ _ _ _ =>
        cases body with
        | choice => exact ⟨_, _, .loop (.select 0)⟩
        | _ => exact False.elim guard

theorem Associated.progress (h : Associated s u)
    (live : ¬ Scoped.Term.Exposes s.control .end) :
    ∃ e t v, Step e s t ∧ Sync e u v ∧ Associated t v := by
  obtain ⟨e, t, st⟩ := h.sound.progress live
  exact ⟨e, t, _, st, h.forward st |>.choose_spec⟩

/-- Each endpoint retains a structural projection witness of its own.
    Different roles can have advanced through different global prefixes. -/
def Origin (r : Fin n) : Endpoint n L → Prop
  | .atType (k := k) _ a => ∃ g : Global n L k 0, Projects r Fin.elim0 Fin.elim0 g a

private theorem branchOrigin {ctx c ls ty} {next : Fin (m+1) → Local n L (k+1) 0}
    (h : Origin r (.atType ctx (.choice c ls ty next))) (i : Fin (m+1)) (mode : Mode) :
    Origin r (advance ctx mode (ty i) (next i)) := by
  obtain ⟨g, eq, ok⟩ := h
  cases g with
  | call j => exact Fin.elim0 j
  | stop => cases eq
  | loop => simp only [candidate] at eq; split at eq <;> cases eq
  | choice ch labels types sub =>
    simp only [candidate] at eq
    split at eq <;> cases eq
    cases ok with
    | choice _ _ all => exact ⟨sub i, rfl, all i⟩

private theorem loopOrigin {ctx u ty a} {body : Local n L (k+1) 1}
    (h : Origin r (.atType ctx (.loop u ty a body))) :
    Origin r (advance ctx (if u then .omega else .zero) ty (unfold u ty body)) := by
  obtain ⟨g, eq, ok⟩ := h
  cases g with
  | call j => exact Fin.elim0 j
  | stop => cases eq
  | choice => simp only [candidate] at eq; split at eq <;> cases eq
  | loop p t arg sub =>
    simp only [candidate] at eq
    split at eq <;> cases eq
    rename_i live
    exact ⟨_, .unfold_live live ok⟩

theorem Move.origin {d p l a} (st : Move d p l a x y) (h : Origin r x) : Origin r y := by
  induction st with
  | act i => exact branchOrigin h i _
  | skip i _ ih => exact ih (branchOrigin h i _)
  | loop _ ih => exact ih (loopOrigin h)

theorem Sync.origin (st : Sync e u v) (h : ∀ r, Origin r (u r)) (r : Fin n) :
    Origin r (v r) := by
  by_cases a : r = e.channel.sender
  · subst r; exact st.send.origin (h _)
  by_cases b : r = e.channel.receiver
  · subst r; exact st.recv.origin (h _)
  rw [st.idle r ⟨a, b⟩]
  exact h r

theorem origin_run {trace} (path : Run Sync trace u v) (h : ∀ r, Origin r (u r)) :
    ∀ r, Origin r (v r) := by
  induction path with
  | empty => exact h
  | cons move _ ih => exact ih (move.origin h)

/-- Literal termination of the local type, with its final context retained. -/
def Ended : Endpoint n L → Prop
  | .atType _ a => a = .stop

theorem Origin.ended (h : Origin r x) (no : ¬ Silent.Productive x.control) :
    Ended x := by
  cases x with
  | atType ctx a =>
    obtain ⟨g, pr⟩ := h
    cases live : occurs r Fin.elim0 g with
    | false => exact pr.1.symm.trans (candidate_absent g live)
    | true =>
      obtain ⟨_, path⟩ := pr.ready live
      exact (no path.visible).elim

theorem Associated.terminal (h : Associated s u) (src : ∀ r, Origin r (u r))
    (done : Scoped.Term.Exposes s.control .end) (r : Fin n) : Ended (u r) := by
  apply (src r).ended
  cases (h.control r).front with
  | absent _ no =>
    rintro ⟨_, _, _, _, _, step⟩
    exact no step
  | send hd _ _ | recv hd _ _ | skip hd _ _ _ =>
    cases hd with | branch ex => cases done.unique ex

/-- A configuration has finished at every role or can synchronise. -/
def ConfigurationProgress (u : Network n L) : Prop :=
  (∀ r, Ended (u r)) ∨ ∃ e v, Sync e u v

theorem Associated.configuration_progress (h : Associated s u) (src : ∀ r, Origin r (u r)) :
    ConfigurationProgress u := by
  by_cases done : Scoped.Term.Exposes s.control .end
  · exact .inl (h.terminal src done)
  obtain ⟨e, _, v, _, sync, _⟩ := h.progress done
  exact .inr ⟨e, v, sync⟩

variable {g : Source n L} {xs : Fin n → Local n L 0 0}

/-- Every reachable configuration has progress, including after the empty run. -/
theorem Source.typeSafety (pr : ∀ r, Projects r Fin.elim0 Fin.elim0 g.tree (xs r))
    {trace} (path : Run Sync trace (initial xs) v) : ConfigurationProgress v := by
  obtain ⟨_, _, assoc⟩ := (Associated.initial (g := g) pr).reverse_run path
  exact assoc.configuration_progress (origin_run path fun r => ⟨g.tree, pr r⟩)

/-- Every reachable global state has an associated progressing configuration
    reached by the same trace from the chosen exact projections. -/
theorem Source.globalTypeSafety (pr : ∀ r, Projects r Fin.elim0 Fin.elim0 g.tree (xs r))
    {trace} (path : Run Step trace (start g) t) :
    ∃ v, Run Sync trace (initial xs) v ∧ Associated t v ∧ ConfigurationProgress v := by
  obtain ⟨v, run, assoc⟩ := (Associated.initial (g := g) pr).forward_run path
  exact ⟨v, run, assoc, Source.typeSafety (g := g) pr run⟩

end Mpst.Refinement.Recursive
