import Mpst.Refinement.Finite.Semantics

namespace Mpst.Refinement
open Scoped

variable {n : Nat} {L X : Type}

inductive Uses (b : Payload X) (c : Channel (Fin n)) : GType n L X → Prop where
  | here : Silent.Head g c bs → Branches.Selects l [b] h bs → Uses b c g
  | later : Silent.Head g d bs → Branches.Selects l s h bs → Uses b c h → Uses b c g

/-- The finite syntax discipline is path-sensitive. Distinct alternatives may
    reuse an identity. A continuation may not rebind it. -/
inductive Form : GType n L X → Prop where
  | stop : Term.Exposes g .end → Form g
  | branch : Silent.Head g c bs → bs.labels.Nodup →
      (∀ {l s h}, Branches.Selects l s h bs →
        ∃ b, s = [b] ∧ (∀ {a d}, Uses a d h → a.name ≠ b.name)) →
      (∀ {l s h}, Branches.Selects l s h bs → Form h) → Form g

variable {g h : GType n L X} {Γ Δ : World n X} {c : Channel (Fin n)}
  {bs : Silent.Menu (Fin n) L (Payload X)} {b : Payload X} {a : Action n L X}

theorem Form.menu (ok : Form g) (hd : Silent.Head g c bs) :
    bs.labels.Nodup ∧ ∀ {l s h}, Branches.Selects l s h bs →
      ∃ b, s = [b] ∧ (∀ {a d}, Uses a d h → a.name ≠ b.name) ∧ Form h := by
  cases ok with
  | stop e => cases hd with | branch f => cases e.unique f
  | branch e nd clean next =>
    obtain ⟨rfl, rfl⟩ := hd.unique e
    refine ⟨nd, ?_⟩
    intro l s h sel
    obtain ⟨_, eq, fresh⟩ := clean sel
    exact ⟨_, eq, fresh, next sel⟩

theorem Uses.before (step : Silent.Step a g h) (u : Uses b c h) : Uses b c g := by
  induction step with
  | select hd _ _ sel => exact .later hd sel u
  | commute hd _ _ _ ih =>
    cases u with
    | here e sel =>
      obtain ⟨rfl, rfl⟩ := e.unique (.branch .branch)
      obtain ⟨_, eq, _⟩ := Silent.singleton sel
      cases eq
      exact .here hd .here
    | later e sel sub =>
      obtain ⟨rfl, rfl⟩ := e.unique (.branch .branch)
      obtain ⟨_, _, rfl⟩ := Silent.singleton sel
      exact .later hd .here (ih sub)

theorem Form.after (ok : Form g) (step : Silent.Step a g h) : Form h := by
  induction step with
  | select hd _ _ sel =>
    obtain ⟨_, _, _, next⟩ := (ok.menu hd).2 sel
    exact next
  | commute hd _ _ move ih =>
    obtain ⟨b, eq, fresh, next⟩ := (ok.menu hd).2 .here
    refine .branch (.branch .branch) (by simp [Branches.labels]) ?_ ?_
    · intro _ _ _ sel
      obtain ⟨_, rfl, rfl⟩ := Silent.singleton sel
      exact ⟨b, eq, fun u => fresh (u.before move)⟩
    · intro _ _ _ sel
      obtain ⟨_, _, rfl⟩ := Silent.singleton sel
      exact ih next

variable [DecidableEq X]

def lookup (Γ : World n X) (x : X) := Γ.find? fun e => decide (e.name = x)

/-- Reordering can reserve a future binder but cannot consume it. -/
def Reserved (Γ : World n X) (g : GType n L X) :=
  ∀ {b c}, Uses b c g → lookup Γ b.name = none ∨
    lookup Γ b.name = some (b.globalEntry c .pending)

theorem reserve_expand (phase : Phase)
    (free : lookup Γ b.name = none ∨ lookup Γ b.name = some (b.globalEntry c .pending)) :
    ∃ Δ, expand (b.globalEntry c phase) Γ = some Δ := by
  induction Γ with
  | nil => exact ⟨_, rfl⟩
  | cons e rest ih =>
    by_cases eq : e.name = b.name
    · simp [lookup, eq] at free
      subst e
      cases phase <;> simp [expand, Payload.globalEntry, Upgrade.allows]
    · simp [lookup, eq] at free
      obtain ⟨_, h⟩ := ih (by simpa [lookup] using free)
      rw [expand, ite_eq_right (show e.name ≠ (b.globalEntry c phase).name from eq), h]
      exact ⟨_, rfl⟩

theorem Reserved.child (r : Reserved Γ g) (ok : Form g) (hd : Silent.Head g c bs)
    (sel : Branches.Selects l [b] h bs) {phase}
    (ex : expand (b.globalEntry c phase) Γ = some Δ) : Reserved Δ h := by
  obtain ⟨_, eq, fresh, _⟩ := (ok.menu hd).2 sel
  cases eq
  intro a d u
  have ne := fresh u
  have same : lookup Δ a.name = lookup Γ a.name := expand_other ex ne
  rw [same]
  exact r (.later hd sel u)

theorem GlobalStep.untouched (step : GlobalStep a (Γ, g) (Δ, h)) {x : X}
    (absent : ∀ {b c}, Uses b c g → b.name ≠ x) : lookup Δ x = lookup Γ x := by
  generalize eq : (Γ, g) = src at step
  generalize eq' : (Δ, h) = dst at step
  induction step generalizing Γ g Δ h with
  | select hd _ _ _ sel ex =>
    cases eq; cases eq'
    exact expand_other ex (Ne.symm (absent (.here hd sel)))
  | commute hd _ _ ex _ ih =>
    cases eq; cases eq'
    exact (ih (fun u => absent (.later hd .here u)) rfl rfl).trans
      (expand_other ex (Ne.symm (absent (.here hd .here))))

theorem GlobalStep.reserve (step : GlobalStep a (Γ, g) (Δ, h))
    (ok : Form g) (r : Reserved Γ g) : Reserved Δ h := by
  generalize eq : (Γ, g) = src at step
  generalize eq' : (Δ, h) = dst at step
  induction step generalizing Γ g Δ h with
  | select hd _ _ _ sel ex =>
    cases eq; cases eq'
    exact r.child ok hd sel ex
  | commute hd _ _ ex move ih =>
    cases eq; cases eq'
    obtain ⟨_, same, fresh, next⟩ := (ok.menu hd).2 .here
    cases same
    have sub := @ih _ _ _ _ next (r.child ok hd .here ex) rfl rfl
    intro b c u
    cases u with
    | here e sel =>
      obtain ⟨rfl, rfl⟩ := e.unique (.branch .branch)
      obtain ⟨_, eq, _⟩ := Silent.singleton sel
      cases eq
      exact .inr ((move.untouched fresh).trans (expand_lookup ex))
    | later e sel use =>
      obtain ⟨rfl, rfl⟩ := e.unique (.branch .branch)
      obtain ⟨_, _, rfl⟩ := Silent.singleton sel
      exact sub use

theorem lift_global (step : Silent.Step a g h) (ok : Form g) (r : Reserved Γ g) :
    ∃ Δ, GlobalStep a (Γ, g) (Δ, h) := by
  induction step generalizing Γ with
  | select hd p q sel =>
    obtain ⟨b, eq, _, _⟩ := (ok.menu hd).2 sel
    rw [eq] at sel
    obtain ⟨_, ex⟩ := reserve_expand .actual (r (.here hd sel))
    exact ⟨_, .select hd p q eq sel ex⟩
  | commute hd p q _ ih =>
    obtain ⟨b, eq, _, next⟩ := (ok.menu hd).2 .here
    subst_vars
    obtain ⟨_, ex⟩ := reserve_expand .pending (r (.here hd .here))
    obtain ⟨_, sub⟩ := ih next (r.child ok hd .here ex)
    exact ⟨_, .commute hd p q ex sub⟩

end Mpst.Refinement
