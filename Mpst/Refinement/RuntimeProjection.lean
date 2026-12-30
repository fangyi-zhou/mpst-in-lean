import Mpst.Refinement.RuntimePreservation
import Mpst.Refinement.Preservation

namespace Mpst.Refinement.Recursive

variable {n k m : Nat} {L : Type} {r : Fin n} {s t : State n L} {e : Event n L}

/-- Projectability of the scoped continuation under all pending prefixes. -/
def State.cursorProjects (r : Fin n) : State n L → Prop
  | .cursor _ g => ∃ x, Projects r Fin.elim0 Fin.elim0 g x
  | .hold _ rest => rest.cursorProjects r

private theorem selected {Γ : World n (Fin k)} {c} {ls : Fin (m+1) → L} {ty}
    {next : Fin (m+1) → Global n L (k+1) 0}
    (h : (State.cursor Γ (.choice c ls ty next)).cursorProjects r) (i : Fin (m+1)) :
    (after Γ c (ty i) (next i)).cursorProjects r := by
  obtain ⟨_, rfl, good⟩ := h
  simp only [candidate] at good
  split at good
  · cases good with
    | choice _ _ all => exact ⟨_, rfl, all i⟩
  · rename_i no
    simp [occurs] at no
    exact ⟨_, candidate_absent _ (no.2 i), .stop⟩

private theorem opened {Γ : World n (Fin k)} {p ty a} {body : Global n L (k+1) 1}
    (h : (State.cursor Γ (.loop p ty a body)).cursorProjects r) :
    (State.cursor (bindData Γ p ty) (unfold p ty body)).cursorProjects r := by
  obtain ⟨_, rfl, good⟩ := h
  simp only [candidate] at good
  split at good
  · rename_i live
    cases good with
    | loop inner => exact ⟨_, candidate_unfold p ty body live, inner.unfolded _ _⟩
  · rename_i no
    exact ⟨_, absent_unfold p ty body (by simpa using no), .stop⟩

theorem Step.cursorProjects (st : Step e s t) (h : s.cursorProjects r) :
    t.cursorProjects r := by
  induction st with
  | select i => exact selected h i
  | pass _ _ ih => exact ih (selected h 0)
  | resume => exact h
  | cross _ _ ih => exact ih h
  | loop _ ih => exact ih (opened h)



/-- A pending payload is already bound at the cursor. Keep its original
    level and refinement in a prefix instead of introducing another binder. -/
inductive RuntimeLocal (n : Nat) (L : Type) where
  | leaf {k : Nat} (a : Local n L k 0)
  | prefix (p : Loop.Prefix n L Nat) (rest : RuntimeLocal n L)

def RuntimeLocal.control : RuntimeLocal n L → Silent.Endpoint (Fin n) L Base
  | .leaf a => erase a
  | .prefix p rest => .branch p.action p.label [p.data.ty.base] rest.control .nil

def State.participates (r : Fin n) : State n L → Bool
  | .cursor _ g => occurs r Fin.elim0 g
  | .hold f rest => Loop.active r f.channel || rest.participates r

/-- If the role is absent, the continuation already projects to end. -/
def surround (r : Fin n) (e : Event n L) (s : State n L) (x : RuntimeLocal n L) :=
  if (State.hold e s).participates r then
    RuntimeLocal.prefix ⟨Loop.guard r e.channel, e.label, e.data⟩ x
  else x

inductive State.Projects (r : Fin n) : State n L → RuntimeLocal n L → Prop where
  | cursor {k : Nat} {Γ : World n (Fin k)} {g : Global n L k 0} {a} :
      Recursive.Projects r Fin.elim0 Fin.elim0 g a → State.Projects r (.cursor Γ g) (.leaf a)
  | hold {e : Event n L} {s : State n L} {x} :
      State.Projects r s x → State.Projects r (.hold e s) (surround r e s x)

theorem State.cursorProjects_iff : s.cursorProjects r ↔ ∃ x, s.Projects r x := by
  induction s with
  | cursor =>
    constructor
    · rintro ⟨_, pr⟩; exact ⟨_, .cursor pr⟩
    · rintro ⟨_, pr⟩; cases pr with | cursor h => exact ⟨_, h⟩
  | hold e s ih =>
    constructor
    · intro h; obtain ⟨_, pr⟩ := ih.mp h; exact ⟨_, .hold pr⟩
    · rintro ⟨_, pr⟩; cases pr with | hold h => exact ih.mpr ⟨_, h⟩

variable {x : RuntimeLocal n L}

theorem State.Projects.absent (h : s.Projects r x) (no : s.participates r = false) :
    x.control = .end ∧ ¬ Silent.Occurs r s.control := by
  induction h with
  | @cursor k Γ g a pr =>
    obtain ⟨rfl, _⟩ := pr
    rw [candidate_absent g no]
    exact ⟨rfl, Recursive.absent g no⟩
  | @hold f s x _ ih =>
    rw [surround, ite_eq_right (by simp [no])]
    simp only [State.participates, Bool.or_eq_false_iff] at no
    obtain ⟨eq, absent⟩ := ih no.2
    refine ⟨eq, ?_⟩
    have hd : Silent.Head (State.hold f s).control f.channel
        (.cons f.label [f.data.ty.base] s.control .nil) := .branch .branch
    intro occ
    cases occ with
    | here head active =>
      obtain ⟨rfl, _⟩ := head.unique hd
      exact active (by simpa [Loop.active, Silent.Outside] using no.1)
    | later head sel sub =>
      obtain ⟨_, rfl⟩ := head.unique hd
      obtain ⟨_, _, rfl⟩ := Silent.singleton sel
      exact absent sub


theorem State.Projects.live (h : s.Projects r x) (yes : s.participates r = true) :
    Silent.Productive x.control := by
  induction h with
  | @cursor k Γ g a pr =>
    obtain ⟨rfl, good⟩ := pr
    change occurs r Fin.elim0 g = true at yes
    rw [show (Fin.elim0 : Fin 0 → Bool) = fun _ => false from funext fun i => Fin.elim0 i] at yes
    obtain ⟨_, path⟩ := ready g Fin.elim0 Fin.elim0 yes good
    exact path.visible
  | @hold f s x _ ih =>
    rw [surround, ite_eq_left yes]
    simp only [RuntimeLocal.control, Loop.guard]
    split
    · exact ⟨_, _, _, _, _, .act .branch .here⟩
    split
    · exact ⟨_, _, _, _, _, .act .branch .here⟩
    rename_i p q
    obtain ⟨_, _, _, _, _, step⟩ := ih (by simpa [State.participates, Loop.active, p, q] using yes)
    exact ⟨_, _, _, _, _, .pre (.skip .branch .here) step⟩

theorem State.Projects.silent (h : s.Projects r x) :
    Silent.Projects r s.control x.control := by
  induction h with
  | cursor pr => exact pr.silent
  | @hold f s x pr ih =>
    apply Silent.ProjectFront.close
    by_cases live : (State.hold f s).participates r = true
    · have hd : Silent.Head (State.hold f s).control f.channel
          (.cons f.label [f.data.ty.base] s.control .nil) := .branch .branch
      rw [surround, ite_eq_left live]
      simp only [RuntimeLocal.control, Loop.guard]
      split
      · exact .send hd (by assumption) (.head .branch) (.one ih)
      split
      · exact .recv hd (by assumption) (.head .branch) (.one ih)
      rename_i p q
      exact .silent hd ⟨p, q⟩ .branch
        (pr.live (by simpa [State.participates, Loop.active, p, q] using live)) ih.front
    · obtain ⟨eq, no⟩ := (pr.hold (e := f)).absent (by simpa using live)
      rw [eq]
      exact .absent no .end


def State.Projectable (s : State n L) := ∀ r, ∃ x, s.Projects r x

theorem State.Projectable.step (h : s.Projectable) (st : Step e s t) : t.Projectable :=
  fun r => cursorProjects_iff.mp (st.cursorProjects (cursorProjects_iff.mpr (h r)))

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
