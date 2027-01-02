import Mpst.Refinement.Runtime.Projection
import Mpst.Refinement.Runtime.Control

namespace Mpst.Refinement.Recursive

variable {n k : Nat} {L : Type} {s t : State n L} {e f : Event n L}
  {Γ : World n (Fin k)} {g : Global n L k 0}

abbrev Binding (n : Nat) := Entry Nat (Refinement Nat) (Knowledge n)

private theorem stable (ty : Refinement (Fin k)) :
    (reTy Fin.succ ty).pred.rename (Option.map level) = ty.pred.rename (Option.map level) := by
  unfold reTy
  simp only [rename_comp]
  have eq : Option.map (@level (k+1)) ∘ Option.map Fin.succ = Option.map (@level k) := by
    funext i; cases i <;> simp
  rw [eq]

theorem world_bind (Γ : World n (Fin k)) (g : Global n L k 0)
    (p ty) (body : Global n L (k+1) 0) :
    (State.cursor (bindData Γ p ty) body).world =
      (State.cursor Γ g).world ++ [⟨k, (stamp ty).ty, ⟨p, .actual⟩⟩] := by
  simp only [State.world, bindData, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, level_succ, level_zero, stable]
  rfl

def Current (s : State n L) (a : Binding n) := a ∈ s.world ∧ a.mode.phase = .actual

def Event.binding (e : Event n L) := e.data.globalEntry e.channel .actual

theorem current_hold {a : Binding n} :
    Current (.hold e s) a ↔ Current s a ∧ a.name ≠ e.data.name := by
  constructor
  · rintro ⟨mem, act⟩
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
    split at eq
    · subst a; contradiction
    · subst a; exact ⟨⟨hu, act⟩, by assumption⟩
  · rintro ⟨⟨mem, act⟩, ne⟩
    exact ⟨List.mem_map.mpr ⟨a, mem, by simp [ne]⟩, act⟩

theorem cursor_lt {a : Binding n} (h : Current (.cursor Γ g) a) : a.name < k := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h.1
  exact level_lt u.name

inductive Sound : State n L → Prop where
  | cursor {k : Nat} {Γ : World n (Fin k)} {g : Global n L k 0} :
      Forms Γ Fin.elim0 g → (Γ.map fun a => level a.name) = List.range k →
      (∀ a ∈ Γ, a.mode.phase = .actual) → Sound (.cursor Γ g)
  | hold {e : Event n L} {s : State n L} : Sound s → Current s e.binding → Sound (.hold e s)

theorem Sound.initial (g : Source n L) : Sound (start g) :=
  .cursor g.formed rfl (by simp)

theorem Sound.names (h : Sound s) : s.world.map Entry.name = List.range s.world.length := by
  induction h with
  | @cursor k Γ g _ names _ =>
    have len : Γ.length = k := by simpa using congrArg List.length names
    simp only [State.world, List.map_map, List.length_map, len]
    exact names
  | hold _ _ ih =>
    rw [State.world, List.map_map, List.length_map, ← ih]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply]
    split <;> rfl

private theorem extend {p ty} {body : Global n L (k+1) 0} (h : Sound (.cursor Γ g))
    (ok : Forms (bindData Γ p ty) (shift Fin.elim0) body) :
    Sound (.cursor (bindData Γ p ty) body) := by
  cases h with
  | cursor _ names actual =>
    have empty : shift (Fin.elim0 : Params n k 0) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [empty] at ok
    refine .cursor ok ?_ ?_
    · simp [bindData, Function.comp_def, names, List.range_succ]
    · intro a mem
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
        exact actual u hu
      · obtain rfl := List.mem_singleton.mp m
        rfl

structure Change (e : Event n L) (s t : State n L) : Prop where
  sound : Sound t
  new : Current t e.binding
  fresh : ∀ a, Current s a → a.name ≠ e.data.name
  keep : ∀ a, Current s a → Current t a

private theorem Change.crossed (h : Change e s t) (mem : Current s f.binding) :
    Change e (.hold f s) (.hold f t) := by
  refine ⟨.hold h.sound (h.keep _ mem), current_hold.mpr ⟨h.new, Ne.symm (h.fresh _ mem)⟩,
    fun a ha => h.fresh a (current_hold.mp ha).1, ?_⟩
  intro a ha
  obtain ⟨act, ne⟩ := current_hold.mp ha
  exact current_hold.mpr ⟨h.keep _ act, ne⟩

private theorem Change.before (h : Change e s t) {u : State n L}
    (le : ∀ a, Current u a → Current s a) : Change e u t :=
  ⟨h.sound, h.new, fun a ha => h.fresh a (le a ha), fun a ha => h.keep a (le a ha)⟩

private theorem retain (p ty) (body : Global n L (k+1) 0)
    (a : Binding n) (ha : Current (.cursor Γ g) a) :
    Current (.cursor (bindData Γ p ty) body) a := by
  rw [Current, world_bind Γ g]
  exact ⟨List.mem_append_left _ ha.1, ha.2⟩

private theorem selected {m : Nat} {c ls ty} {next : Fin (m+1) → Global n L (k+1) 0}
    (wf : Sound (.cursor Γ (.choice c ls ty next))) (i : Fin (m+1)) :
    Change ⟨c, ls i, stamp (ty i)⟩ (.cursor Γ (.choice c ls ty next))
      (after Γ c (ty i) (next i)) := by
  refine ⟨?_, ?_, fun a ha => Nat.ne_of_lt (cursor_lt ha), retain _ _ _⟩
  · apply extend wf
    cases wf with | cursor ok _ _ => cases ok with | choice _ _ branches => exact branches i
  · rw [Current, after, world_bind Γ (.choice c ls ty next)]
    exact ⟨List.mem_append_right _ List.mem_cons_self, rfl⟩

theorem Step.change (st : Step e s t) (wf : Sound s) : Change e s t := by
  induction st with
  | select i => exact selected wf i
  | pass _ _ ih =>
    have move := selected wf 0
    apply ((ih move.sound).crossed move.new).before
    exact fun a ha => current_hold.mpr ⟨move.keep a ha, move.fresh a ha⟩
  | resume =>
    cases wf with
    | hold ok mem => exact ⟨ok, mem, fun _ ha => (current_hold.mp ha).2,
        fun _ ha => (current_hold.mp ha).1⟩
  | cross _ _ ih =>
    cases wf with | hold ok mem => exact (ih ok).crossed mem
  | loop _ ih =>
    have h := wf
    cases h with
    | cursor ok _ _ => exact (ih (extend wf ok.unfolded)).before (retain _ _ _)

theorem Sound.run {trace} (h : Sound s) (path : Run Step trace s t) : Sound t := by
  induction path with
  | empty => exact h
  | cons st _ ih => exact ih (st.change h).sound

/-! ## Preservation of formation and projectability -/

/-- Both obligations of Chapter 3 on the symbolic runtime. -/
structure State.WellFormed (s : State n L) : Prop where
  sound : Sound s
  projects : s.Projectable

theorem State.WellFormed.initial {g : Source n L} (h : g.Projectable) :
    (start g).WellFormed :=
  ⟨.initial g, fun r => cursorProjects_iff.mp (h r)⟩

theorem State.WellFormed.step (h : s.WellFormed) (st : Step e s t) : t.WellFormed :=
  ⟨(st.change h.sound).sound, h.projects.step st⟩

theorem State.WellFormed.run {trace} (h : s.WellFormed) (path : Run Step trace s t) :
    t.WellFormed := by
  induction path with
  | empty => exact h
  | cons st _ ih => exact ih (h.step st)

theorem Source.preservation {g : Source n L} (h : g.Projectable) {trace}
    (path : Run Step trace (start g) t) : t.WellFormed :=
  (State.WellFormed.initial h).run path

end Mpst.Refinement.Recursive
