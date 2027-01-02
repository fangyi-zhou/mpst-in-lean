import Mpst.Refinement.Finite.Endpoint

namespace Mpst.Refinement

variable {n : Nat} {L X : Type} [DecidableEq X]
  {g h : GlobalState n L X} {s t : Config n L X} {a : Action n L X}

/-- No equality of contexts is imposed on a role waiting to traverse an
    old silent prefix. Both sides maintain their own binding invariant. -/
structure Associated (g : GlobalState n L X) (s : Config n L X) : Prop where
  form : Form g.2
  reserved : Reserved g.1 g.2
  clean : ∀ r, Clean (s r).1 (s r).2
  control : Silent.Associated g.2 (Config.control s)

def initial (m : Silent.Network (Fin n) L (Payload X)) : Config n L X :=
  fun r => ([], m r)

theorem associated_initial {G : GType n L X} {m : Silent.Network (Fin n) L (Payload X)}
    (form : Form G) (proj : ∀ r, Silent.Projects r G (m r)) :
    Associated ([], G) (initial m) :=
  ⟨form, fun _ => .inl rfl, fun r => project_clean form (proj r) (by simp [initial]),
    fun r => (proj r).related⟩

theorem lift_sync {m} (ok : ∀ r, Clean (s r).1 (s r).2)
    (step : Silent.Sync a (Config.control s) m) : ∃ t, ConfigStep a s t := by
  obtain ⟨u, send⟩ := lift_local step.send (ok a.sender)
  obtain ⟨v, recv⟩ := lift_local step.recv (ok a.receiver)
  let t := fun r => if r = a.sender then (u, m r) else if r = a.receiver then (v, m r) else s r
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [t, Config.control] using send
  · simpa [t, Config.control, Ne.symm a.distinct] using recv
  · intro r p q; simp [t, p, q]

theorem Associated.after (ok : Associated g s) (st : GlobalStep a g h)
    (localMove : ConfigStep a s t) : Associated h t := by
  refine ⟨ok.form.after st.control, st.reserve ok.form ok.reserved, ?_,
    ok.control.after st.control localMove.silent⟩
  intro r
  by_cases p : r = a.sender
  · subst r; exact localMove.send.clean (ok.clean _)
  by_cases q : r = a.receiver
  · subst r; exact localMove.recv.clean (ok.clean _)
  rw [localMove.idle r p q]
  exact ok.clean _

theorem Associated.forward (ok : Associated g s) (step : GlobalStep a g h) :
    ∃ t, ConfigStep a s t ∧ Associated h t := by
  obtain ⟨_, sync, _⟩ := ok.control.forward step.control
  obtain ⟨_, move⟩ := lift_sync ok.clean sync
  exact ⟨_, move, ok.after step move⟩

theorem Associated.reverse (ok : Associated g s) (move : ConfigStep a s t) :
    ∃ h, GlobalStep a g h ∧ Associated h t := by
  obtain ⟨_, step, _⟩ := ok.control.reverse move.silent
  obtain ⟨_, act⟩ := lift_global step ok.form ok.reserved
  exact ⟨_, act, ok.after act move⟩

def Bisimulation (B : GlobalState n L X → Config n L X → Prop) :=
  ∀ ⦃g s⦄, B g s →
    (∀ ⦃a h⦄, GlobalStep a g h → ∃ t, ConfigStep a s t ∧ B h t) ∧
    (∀ ⦃a t⦄, ConfigStep a s t → ∃ h, GlobalStep a g h ∧ B h t)

theorem bisimulation : Bisimulation (Associated (n := n) (L := L) (X := X)) :=
  fun _ _ ok => ⟨fun _ _ => ok.forward, fun _ _ => ok.reverse⟩

theorem operational_correspondence {G : GType n L X} {m : Silent.Network (Fin n) L (Payload X)}
    (form : Form G) (proj : ∀ r, Silent.Projects r G (m r)) :
    ∃ B, Bisimulation B ∧ B ([], G) (initial m) :=
  ⟨Associated, bisimulation, associated_initial form proj⟩

theorem Associated.run {trace} (ok : Associated g s) (path : Run GlobalStep trace g h) :
    ∃ t, Run ConfigStep trace s t ∧ Associated h t := by
  induction path generalizing s with
  | empty => exact ⟨_, .empty, ok⟩
  | cons step _ ih =>
    obtain ⟨_, move, next⟩ := ok.forward step
    obtain ⟨_, rest, last⟩ := ih next
    exact ⟨_, .cons move rest, last⟩

end Mpst.Refinement
