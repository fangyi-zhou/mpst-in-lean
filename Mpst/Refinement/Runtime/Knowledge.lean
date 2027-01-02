import Mpst.Refinement.Runtime.Correspondence

namespace Mpst.Refinement.Recursive

variable {n : Nat} {L : Type} {s : State n L} {e : Event n L} {r : Fin n}
  {x : Endpoint n L} {u : Network n L}

private theorem uniqueName {xs : World n Nat} (nd : (xs.map Entry.name).Nodup)
    {a b : Binding n} (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.name = b.name) : a = b := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact (no (List.mem_map.mpr ⟨_, mb, eq.symm⟩)).elim
    · exact (no (List.mem_map.mpr ⟨_, ma, eq⟩)).elim
    · exact ih tail ma mb

private theorem outside_hold (wf : Sound s) (mem : Current s e.binding)
    (out : Silent.Outside r e.channel) :
    project r (.hold e s : State n L).world = project r s.world := by
  simp only [State.world, project, List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply]
  split
  · rename_i eq
    have nd : (s.world.map Entry.name).Nodup := by rw [wf.names]; exact List.nodup_range
    obtain rfl := uniqueName nd ha mem.1 eq
    simp [Event.binding, Payload.globalEntry, Entry.map, Knowledge.atRole, out.1, out.2]
  · rfl

private def reserve (name : Nat) (a : Entry Nat (Refinement Nat) Mode) :=
  if a.name = name ∧ a.mode = .omega then { a with mode := .pending } else a

private theorem project_hold :
    project r (.hold e s : State n L).world =
      (project r s.world).map (reserve e.data.name) := by
  simp only [State.world, project, List.map_map]
  apply List.map_congr_left
  intro a _
  by_cases eq : a.name = e.data.name
  · cases h : a.mode.phase <;> cases m : a.mode.knows r <;>
      simp [eq, Entry.map, reserve, Knowledge.atRole, h, m]
  · simp [eq, Entry.map, reserve]

theorem Related.context (h : Related r s x) (wf : Sound s) :
    x.context <+: project r s.world := by
  induction h with
  | cursor _ _ pre eq => rw [← eq]; exact pre
  | skip out _ ih =>
    cases wf with
    | hold ok mem => rw [outside_hold ok mem out]; exact ih ok
  | @wait e d p s x y _ offer _ ih =>
    cases wf with
    | hold ok _ =>
      obtain ⟨extra, he⟩ := offer.step.records
      obtain ⟨tail, ht⟩ := ih ok
      have nd : ((project r s.world).map Entry.name).Nodup := by
        have eq : (project r s.world).map Entry.name = s.world.map Entry.name := by
          simp [project, Function.comp_def, Entry.map]
        rw [eq, ok.names]
        exact List.nodup_range
      rw [← ht, he, List.map_append, List.map_append] at nd
      have no := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
      have stable : x.context.map (reserve e.data.name) = x.context := by
        refine Eq.trans (b := x.context.map id) (List.map_congr_left ?_) (List.map_id _)
        intro a mem
        have ne : a.name ≠ e.data.name := no _ (List.mem_map.mpr
          ⟨a, List.mem_append_left extra mem, rfl⟩) _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
        simp [reserve, ne]
      rw [project_hold, ← ht, he, List.append_assoc, List.append_assoc, List.map_append, stable]
      exact List.prefix_append _ _

theorem Associated.context (h : Associated s u) (r : Fin n) :
    (u r).context <+: project r s.world :=
  (h.symbolic r).context h.sound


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

end Mpst.Refinement.Recursive
