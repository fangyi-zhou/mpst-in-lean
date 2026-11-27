import Mpst.Global

namespace Mpst.Linear

/-- A synchronous communication between distinct roles in the Agda development. -/
structure Action (n l : Nat) where
  sender : Fin n
  receiver : Fin n
  distinct : sender ≠ receiver
  label : Fin l
  deriving DecidableEq

variable {n l : Nat}

def Action.Disjoint (a b : Action n l) : Prop :=
  a.sender ≠ b.sender ∧ a.sender ≠ b.receiver ∧
  a.receiver ≠ b.sender ∧ a.receiver ≠ b.receiver

/-- The recursion-free, singleton-message fragment from `Global.agda`. -/
inductive Global (n l : Nat) where
  | end
  | msg (act : Action n l) (tail : Global n l)

def Global.toCore : Global n l → Mpst.Global (Fin n) (Fin l) Unit
  | .end => .end
  | .msg a g => .comm a.sender a.receiver a.distinct (a.label, [], g.toCore) []

inductive Global.Step (a : Action n l) : Global n l → Global n l → Prop where
  | consume : Step a (.msg a g) g
  | commute : a.Disjoint b → Step a g g' → Step a (.msg b g) (.msg b g')

inductive Local (n l : Nat) where
  | end
  | send (peer : Fin n) (label : Fin l) (tail : Local n l)
  | recv (peer : Fin n) (label : Fin l) (tail : Local n l)
  deriving DecidableEq

abbrev Configuration (n l : Nat) := Fin n → Local n l

def Local.prepend (a : Action n l) (p : Fin n) (next : Local n l) : Local n l :=
  if p = a.sender then .send a.receiver a.label next
  else if p = a.receiver then .recv a.sender a.label next
  else next

def project : Global n l → Configuration n l
  | .end, _ => .end
  | .msg a tail, p => Local.prepend a p (project tail p)

/-- The sender and receiver consume matching prefixes in one step. Every other role is unchanged. -/
def ConfigStep (a : Action n l) (c c' : Configuration n l) : Prop :=
  ∀ p, c p = Local.prepend a p (c' p)

@[simp] theorem Local.prepend_sender (a : Action n l) (t : Local n l) :
    Local.prepend a a.sender t = .send a.receiver a.label t := by
  simp [Local.prepend]

@[simp] theorem Local.prepend_receiver (a : Action n l) (t : Local n l) :
    Local.prepend a a.receiver t = .recv a.sender a.label t := by
  simp [Local.prepend, Ne.symm a.distinct]

private theorem prepend_comm {a b : Action n l} (h : a.Disjoint b) (p : Fin n) (t : Local n l) :
    Local.prepend a p (Local.prepend b p t) = Local.prepend b p (Local.prepend a p t) := by
  obtain ⟨hss, hsr, hrs, hrr⟩ := h
  by_cases hs : p = a.sender
  · subst p
    simp [Local.prepend, hss, hsr]
  by_cases hr : p = a.receiver
  · subst p
    simp [Local.prepend, hs, hrs, hrr]
  simp [Local.prepend, hs, hr]

/-- Port of the forward simulation in `Soundness.agda`. -/
theorem soundness {a : Action n l} {g g' : Global n l} (h : g.Step a g') :
    ConfigStep a (project g) (project g') := by
  induction h with
  | consume => intro p; rfl
  | @commute b g g' disjoint _ ih =>
    intro p
    change Local.prepend b p (project g p) = Local.prepend a p (Local.prepend b p (project g' p))
    rw [ih p, prepend_comm disjoint p]

private theorem action_ext {a b : Action n l}
    (sender : a.sender = b.sender) (receiver : a.receiver = b.receiver)
    (label : a.label = b.label) : a = b := by
  cases a
  cases b
  cases sender
  cases receiver
  cases label
  rfl

private theorem match_or_disjoint {a b : Action n l}
    {tail : Global n l} {c : Configuration n l}
    (h : ConfigStep a (project (.msg b tail)) c) :
    a = b ∨ a.Disjoint b := by
  have send := h a.sender
  have recv := h a.receiver
  simp only [project, Local.prepend_sender, Local.prepend_receiver] at send recv
  by_cases hss : a.sender = b.sender
  · simp [Local.prepend, hss] at send
    exact .inl (action_ext hss send.1.symm send.2.1.symm)
  by_cases hsr : a.sender = b.receiver
  · simp [Local.prepend, hsr, Ne.symm b.distinct] at send
  by_cases hrs : a.receiver = b.sender
  · simp [Local.prepend, hrs] at recv
  by_cases hrr : a.receiver = b.receiver
  · simp [Local.prepend, hrr, Ne.symm b.distinct] at recv
    exact (hss recv.1.symm).elim
  exact .inr ⟨hss, hsr, hrs, hrr⟩

private def Local.peel (a : Action n l) (p : Fin n) (t : Local n l) : Local n l :=
  if p = a.sender ∨ p = a.receiver then
    match t with
    | .send _ _ tail | .recv _ _ tail => tail
    | .end => .end
  else t

@[simp] private theorem peel_prepend (a : Action n l) (p : Fin n) (t : Local n l) :
    Local.peel a p (Local.prepend a p t) = t := by
  by_cases hp : p = a.sender
  · simp [Local.peel, Local.prepend, hp]
  by_cases hq : p = a.receiver <;> simp [Local.peel, Local.prepend, hp, hq, Ne.symm a.distinct]

/-- Port of the converse simulation in `Completeness.agda`. -/
theorem completeness {a : Action n l} {g : Global n l} {c : Configuration n l}
    (h : ConfigStep a (project g) c) :
    ∃ g', g.Step a g' ∧ project g' = c := by
  induction g generalizing c with
  | «end» =>
    have sender := h a.sender
    simp [project, Local.prepend] at sender
  | msg b tail ih =>
    rcases match_or_disjoint h with same | disjoint
    · subst b
      refine ⟨tail, .consume, funext fun p => ?_⟩
      have eq := congrArg (Local.peel a p) (h p)
      simpa only [project, peel_prepend] using eq
    · let residual : Configuration n l := fun p => Local.peel b p (c p)
      have tailStep : ConfigStep a (project tail) residual := by
        intro p
        have eq := congrArg (Local.peel b p) (h p)
        simp only [project, peel_prepend] at eq
        by_cases hs : p = a.sender
        · subst p
          simp [residual, Local.peel, Local.prepend, disjoint.1, disjoint.2.1] at eq ⊢
          exact eq
        by_cases hr : p = a.receiver
        · subst p
          simp [residual, Local.peel, Local.prepend, hs, disjoint.2.2.1, disjoint.2.2.2] at eq ⊢
          exact eq
        simpa [residual, Local.prepend, hs, hr] using eq
      obtain ⟨tail', step, eq⟩ := ih tailStep
      refine ⟨.msg b tail', .commute disjoint step, funext fun p => ?_⟩
      change Local.prepend b p (project tail' p) = c p
      rw [eq]
      change Local.prepend b p (Local.peel b p (c p)) = c p
      by_cases active : p = b.sender ∨ p = b.receiver
      · obtain hs | hr := active
        · subst p
          have inactive := h b.sender
          have preserve : Local.prepend a b.sender (c b.sender) = c b.sender := by
            simp [Local.prepend, Ne.symm disjoint.1, Ne.symm disjoint.2.2.1]
          simp only [project, preserve] at inactive
          rw [← inactive, peel_prepend]
        · subst p
          have inactive := h b.receiver
          have preserve : Local.prepend a b.receiver (c b.receiver) = c b.receiver := by
            simp [Local.prepend, Ne.symm disjoint.2.1, Ne.symm disjoint.2.2.2]
          simp only [project, preserve] at inactive
          rw [← inactive, peel_prepend]
      · have hs : p ≠ b.sender := fun eq => active (.inl eq)
        have hr : p ≠ b.receiver := fun eq => active (.inr eq)
        simp [Local.prepend, Local.peel, hs, hr]

theorem step_iff {a : Action n l} {g : Global n l} {c : Configuration n l} :
    ConfigStep a (project g) c ↔ ∃ g', g.Step a g' ∧ project g' = c := by
  constructor
  · exact completeness
  · rintro ⟨_, h, rfl⟩
    exact soundness h

end Mpst.Linear
