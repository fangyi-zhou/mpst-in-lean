import Mpst.Refinement.Finite.Scope

namespace Mpst.Silent
open Scoped

variable {R L S : Type} {r : R} {g h : Protocol R L S} {x : Endpoint R L S}
  {P Q : Rel R L S} {a : Communication R L S} {c : Channel R} {bs : Menu R L S}

theorem Aligned.map {ts} (t : Aligned P bs ts) (f : ∀ {g y}, P g y → Q g y) :
    Aligned Q bs ts := by
  refine ⟨t.globalLabels, t.localLabels, ?_, t.origin⟩
  intro _ _ _ sel
  obtain ⟨y, pick, next⟩ := t.project sel
  exact ⟨y, pick, f next⟩

theorem ProjectFront.map (t : ProjectFront r P g x) (f : ∀ {g y}, P g y → Q g y) :
    ProjectFront r Q g x := by
  induction t with
  | absent no e => exact .absent no e
  | send hd eq e m => exact .send hd eq e (m.map f)
  | recv hd eq e m => exact .recv hd eq e (m.map f)
  | skip hd out e live m _ ih => exact .skip hd out e live m ih

theorem Projects.front (t : Projects r g x) : ProjectFront r (Projects r) g x := by
  obtain ⟨P, mem, closed⟩ := t
  exact (closed mem).map fun v => ⟨P, v, closed⟩

theorem ProjectFront.close (t : ProjectFront r (Projects r) g x) : Projects r g x :=
  ⟨ProjectFront r (Projects r), t, fun v => v.map Projects.front⟩

def Projectable (r : R) (g : Protocol R L S) := ∃ x, Projects r g x

theorem Projectable.absent (no : ¬ Occurs r g) : Projectable r g :=
  ⟨.end, ProjectFront.close (.absent no .end)⟩

theorem Projectable.child (t : Projectable r g) (hd : Head g c bs)
    {k s} (sel : Branches.Selects k s h bs) : Projectable r h := by
  obtain ⟨x, p⟩ := t
  cases p.front with
  | absent no _ => exact .absent fun u => no (.later hd sel u)
  | send e _ _ m | recv e _ _ m =>
    obtain ⟨_, rfl⟩ := e.unique hd
    obtain ⟨_, _, next⟩ := m.project sel
    exact ⟨_, next⟩
  | skip e _ _ _ m next =>
    obtain ⟨_, rfl⟩ := e.unique hd
    obtain ⟨_, pick, _⟩ := m.project sel
    exact ⟨_, (next sel pick).close⟩

theorem Projects.live (t : Projects r g x) (o : Occurs r g) : Productive x := by
  cases t.front with
  | absent no _ => exact (no o).elim
  | send _ _ e _ | recv _ _ e _ =>
    cases e with | head hd => exact ⟨_, _, _, _, _, .act hd .here⟩
  | skip _ _ e f _ _ =>
    cases e with
    | head hd =>
      obtain ⟨_, _, _, _, _, v⟩ := f.live .here
      exact ⟨_, _, _, _, _, .pre (.skip hd .here) v⟩

theorem absent_wrap {l s} (out : Outside r c) (no : ¬ Occurs r g) :
    ¬ Occurs r (Silent.wrap c l s g) := by
  have hd : Head (Silent.wrap c l s g) c (.cons l s g .nil) := .branch .branch
  intro occ
  cases occ with
  | here head active =>
    obtain ⟨rfl, _⟩ := head.unique hd
    exact active out
  | later head sel sub =>
    obtain ⟨_, rfl⟩ := head.unique hd
    obtain ⟨_, _, rfl⟩ := singleton sel
    exact no sub

theorem Projectable.wrap {l s} (t : Projectable r g) : Projectable r (Silent.wrap c l s g) := by
  obtain ⟨x, pr⟩ := t
  have hd : Head (Silent.wrap c l s g) c (.cons l s g .nil) := .branch .branch
  by_cases p : r = c.sender
  · exact ⟨_, ProjectFront.close (.send hd p (.head .branch) (.one pr))⟩
  by_cases q : r = c.receiver
  · exact ⟨_, ProjectFront.close (.recv hd q (.head .branch) (.one pr))⟩
  by_cases o : Occurs r g
  · exact ⟨_, ProjectFront.close (.silent hd ⟨p,q⟩ .branch (pr.live o) pr.front)⟩
  exact .absent (absent_wrap ⟨p, q⟩ o)

theorem Projectable.step (t : Projectable r g) (st : Step a g h) : Projectable r h := by
  induction st with
  | select hd _ _ sel => exact t.child hd sel
  | commute hd _ _ _ ih => exact (ih (t.child hd .here)).wrap

end Mpst.Silent

namespace Mpst.Refinement

variable {n : Nat} {L X : Type} [DecidableEq X] {u v : GlobalState n L X}

structure WellFormed (u : GlobalState n L X) : Prop extends Valid u where
  projects : ∀ r, Silent.Projectable r u.2

theorem WellFormed.step {a} (wf : WellFormed u) (move : GlobalStep a u v) : WellFormed v :=
  ⟨wf.toValid.step move, fun r => (wf.projects r).step move.control⟩

theorem WellFormed.run {trace} (wf : WellFormed u) (path : Run GlobalStep trace u v) :
    WellFormed v := by
  induction path with
  | empty => exact wf
  | cons st _ ih => exact ih (wf.step st)

theorem WellFormed.progress (wf : WellFormed u) (active : ¬ Scoped.Term.Exposes u.2 .end) :
    ∃ a v, GlobalStep a u v :=
  Refinement.progress wf.form wf.reserved active

theorem WellFormed.initial_network {G : GType n L X} (wf : WellFormed ([], G)) :
    ∃ m, (∀ r, Silent.Projects r G (m r)) ∧ Associated ([], G) (initial m) := by
  let m := fun r => Classical.choose (wf.projects r)
  have proj : ∀ r, Silent.Projects r G (m r) := fun r => Classical.choose_spec (wf.projects r)
  exact ⟨m, proj, associated_initial wf.form proj⟩

theorem WellFormed.correspondence {G : GType n L X} (wf : WellFormed ([], G)) :
    ∃ m B, (∀ r, Silent.Projects r G (m r)) ∧ Bisimulation B ∧ B ([], G) (initial m) := by
  obtain ⟨m, proj, assoc⟩ := wf.initial_network
  exact ⟨m, Associated, proj, bisimulation, assoc⟩

end Mpst.Refinement
