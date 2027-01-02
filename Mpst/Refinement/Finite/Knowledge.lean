import Mpst.Refinement.Finite.Correspondence

namespace Mpst.Refinement

variable {n : Nat} {L X M : Type} [DecidableEq X]

def findEntry (ctx : Context X (Refinement X) M) (x : X) :=
  ctx.find? fun a => decide (a.name = x)

theorem expand_prior [Upgrade M] {e old : Entry X (Refinement X) M} {Γ Δ}
    (ok : expand e Γ = some Δ) {x : X} (prev : findEntry Γ x = some old) :
    findEntry Δ x = some old ∨
      (old.name = e.name ∧ old.ty = e.ty ∧ Upgrade.allows old.mode e.mode ∧
        findEntry Δ x = some e) := by
  by_cases eq : x = e.name
  · subst x
    right
    induction Γ generalizing Δ with
    | nil => cases prev
    | cons a rest ih =>
      by_cases h : a.name = e.name
      · simp [findEntry, h] at prev
        subst a
        have hit := expand_lookup ok
        simp [expand, h] at ok
        exact ⟨h, ok.1.1, ok.1.2, hit⟩
      · simp [expand, h] at ok
        obtain ⟨_, ht, rfl⟩ := ok
        simpa [findEntry, h] using ih ht (by simpa [findEntry, h] using prev)
  · exact .inl ((expand_other ok eq).trans prev)

variable {a : Action n L X} {g h : GlobalState n L X}

theorem GlobalStep.records (step : GlobalStep a g h) :
    ∃ b, a.payloads = [b] ∧ lookup h.1 b.name =
      some (b.globalEntry (Scoped.Global.channel a) .actual) := by
  induction step with
  | select hd p q eq _ ex =>
    have same : ∀ c : Scoped.Channel (Fin n), a.sender = c.sender → a.receiver = c.receiver →
        c = Scoped.Global.channel a := by
      rintro ⟨_, _, _⟩ rfl rfl
      rfl
    cases same _ p q
    exact ⟨_, eq, expand_lookup ex⟩
  | commute _ _ _ _ _ ih => exact ih

theorem GlobalStep.knowledge (step : GlobalStep a g h) {x old}
    (prev : lookup g.1 x = some old) :
    lookup h.1 x = some old ∨
      (old.mode.phase = .pending ∧ a.payloads = [⟨old.name, old.ty⟩] ∧
       lookup h.1 x = some (old.map Knowledge.promote)) := by
  induction step with
  | select _ _ _ eq _ ex =>
    rcases expand_prior ex prev with keep | ⟨hn, ht, allowed, now⟩
    · exact .inl keep
    simp [Upgrade.allows, Payload.globalEntry] at allowed
    have same := funext (of_decide_eq_true allowed)
    rcases old with ⟨name, ty, knows, phase⟩
    simp [Payload.globalEntry] at hn ht same
    subst_vars
    cases phase
    · exact .inr ⟨rfl, eq, now⟩
    · exact .inl now
  | commute _ _ _ ex _ ih =>
    apply ih
    rcases expand_prior ex prev with keep | ⟨hn, ht, allowed, now⟩
    · exact keep
    simp [Upgrade.allows, Payload.globalEntry] at allowed
    have same := funext (of_decide_eq_true allowed.1)
    rcases old with ⟨name, ty, knows, phase⟩
    simp [Payload.globalEntry] at hn ht same allowed
    subst_vars
    cases phase <;> simp_all [Payload.globalEntry, findEntry, lookup]

variable {u v : LocalState n L X} {dir p k s}

theorem LocalStep.records (step : LocalStep dir p k s u v) :
    ∃ b, s = [b] ∧ findEntry v.1 b.name = some (b.entry .omega) := by
  induction step with
  | act _ eq _ ex => exact ⟨_, eq, expand_lookup ex⟩
  | pre _ _ _ _ ih => exact ih

theorem LocalStep.knowledge (step : LocalStep dir p k s u v) {x old}
    (prev : findEntry u.1 x = some old) :
    findEntry v.1 x = some old ∨
      (old.mode = .pending ∧ s = [⟨old.name, old.ty⟩] ∧
        findEntry v.1 x = some {old with mode := .omega}) := by
  induction step with
  | act _ eq _ ex =>
    rcases expand_prior ex prev with keep | ⟨hn, ht, allowed, now⟩
    · exact .inl keep
    rcases old with ⟨name, ty, mode⟩
    simp [Payload.entry, Upgrade.allows] at hn ht allowed
    subst_vars
    cases mode with
    | zero => contradiction
    | pending => exact .inr ⟨rfl, rfl, now⟩
    | omega => exact .inl now
  | pre _ _ ex _ ih =>
    apply ih
    rcases expand_prior ex prev with keep | ⟨hn, ht, allowed, now⟩
    · exact keep
    rcases old with ⟨name, ty, mode⟩
    simp [Payload.entry, Upgrade.allows] at hn ht allowed
    subst_vars
    exact now

/-- Symbolic progress requires no proof that a refinement has an inhabitant. -/
theorem progress (form : Form g.2) (ready : Reserved g.1 g.2)
    (active : ¬ Scoped.Term.Exposes g.2 .end) : ∃ a h, GlobalStep a g h := by
  rcases g with ⟨Γ, t⟩
  change Form t at form
  have orig := form
  cases form with
  | stop e => exact (active e).elim
  | @branch t c bs hd _ _ _ =>
    cases hd with
    | @branch l s f rest _ =>
      let a : Action n L X := ⟨c.sender, c.receiver, c.distinct, l, s⟩
      have move : Silent.Step a t f := .select (.branch (by assumption)) rfl rfl .here
      obtain ⟨_, step⟩ := lift_global move orig ready
      exact ⟨_, _, step⟩

theorem Associated.progress {m} (ok : Associated g m) (active : ¬ Scoped.Term.Exposes g.2 .end) :
    ∃ a t, ConfigStep a m t := by
  obtain ⟨_, _, step⟩ := Refinement.progress ok.form ok.reserved active
  obtain ⟨_, move, _⟩ := ok.forward step
  exact ⟨_, _, move⟩

end Mpst.Refinement
