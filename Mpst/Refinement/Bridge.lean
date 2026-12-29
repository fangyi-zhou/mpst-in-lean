import Mpst.Refinement.Frontier

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k m b : Nat} {L : Type} {r : Fin n}
  {P : Silent.Rel (Fin n) L Base}

private theorem wrapLoop {g : Scoped.Global (Fin n) L Base 1}
    {x : Term (Silent.Guard (Fin n)) L Base 1}
    (h : Silent.ProjectFront r P g.unfold x.unfold) (live : Silent.Productive x.unfold) :
    Silent.ProjectFront r P (.mu g) (.mu x) := by
  cases h with
  | absent _ e =>
    obtain ⟨_, _, _, _, _, v⟩ := live
    exact (v.at_end e).elim
  | send hd eq ex al =>
    cases hd with | branch a =>
      cases ex with | head e => exact .send (.branch (.unfold a)) eq (.head (.unfold e)) al
  | recv hd eq ex al =>
    cases hd with | branch a =>
      cases ex with | head e => exact .recv (.branch (.unfold a)) eq (.head (.unfold e)) al
  | skip hd idle ex fam al sub =>
    cases hd with | branch a =>
      cases ex with | head e => exact .skip (.branch (.unfold a)) idle (.head (.unfold e)) fam al sub

private theorem align {ls : Fin m → L} {s : Fin m → Base}
    {f : Fin m → Silent.Protocol (Fin n) L Base} {u : Fin m → Silent.Endpoint (Fin n) L Base}
    (dist : ∀ i j, ls i = ls j → i = j) (rel : ∀ i, P (f i) (u i)) :
    Silent.Aligned P (menu ls s f) (menu ls s u) := by
  refine ⟨menu_nodup _ _ _ dist, menu_nodup _ _ _ dist, ?_, ?_⟩
  · intro _ _ _ pick
    obtain ⟨i, rfl, rfl, rfl⟩ := menu_index _ _ _ pick
    exact ⟨_, menu_pick _ _ _ i, rel i⟩
  · intro _ _ _ pick
    obtain ⟨i, rfl, rfl, _⟩ := menu_index _ _ _ pick
    exact ⟨_, menu_pick _ _ _ i⟩

private theorem skip {ls : Fin (m+1) → L} {s : Fin (m+1) → Base}
    {c : Channel (Fin n)} {next : Fin (m+1) → Local n L k 0}
    {f : Fin (m+1) → Silent.Protocol (Fin n) L Base}
    (idle : Silent.Outside r c) (dist : ∀ i j, ls i = ls j → i = j)
    (sil : ∀ i j, i ≠ j → Compatible (next i) (next j))
    (paths : ∀ i, Ready b (next i))
    (sub : ∀ i, Silent.ProjectFront r P (f i) (erase (next i))) :
    Silent.ProjectFront r P (node c ls s f) (node .sum ls s (fun i => erase (next i))) := by
  have hd : Silent.Head (node c ls s f) c (menu ls s f) := .branch .branch
  have ex : Silent.Exposed (node .sum ls s (fun i => erase (next i))) .sum
      (menu ls s (fun i => erase (next i))) := .head .branch
  refine .skip hd idle ex ⟨?_, ?_⟩ (align dist (fun _ => trivial)) ?_
  · intro _ _ _ h
    obtain ⟨i, _, _, rfl⟩ := menu_index _ _ _ h
    exact (paths i).visible
  · intro _ _ _ _ _ _ a z ne
    obtain ⟨i, rfl, _, rfl⟩ := menu_index _ _ _ a
    obtain ⟨j, rfl, _, rfl⟩ := menu_index _ _ _ z
    exact (sil i j (fun e => ne (congrArg ls e))).silent
  · intro _ _ _ _ a z
    obtain ⟨i, rfl, _, rfl⟩ := menu_index _ _ _ a
    obtain ⟨j, eq, _, rfl⟩ := menu_index _ _ _ z
    obtain rfl := dist _ _ eq
    exact sub _

/-- Coinduction is needed only at a visible guard. At a silent sum
    we must justify all continuations before closing the frontier. -/
def Image (r : Fin n) : Silent.Rel (Fin n) L Base :=
  fun u v => ∃ (k : Nat) (g : Global n L k 0) (x : Local n L k 0),
    Projects r Fin.elim0 Fin.elim0 g x ∧ u = erase g ∧ v = erase x


private theorem frontier {g : Global n L k 0} {x : Local n L k 0}
    (pr : Projects r Fin.elim0 Fin.elim0 g x) (path : Ready b x) :
    Silent.ProjectFront r (Image r) (erase g) (erase x) := by
  induction b generalizing k with
  | zero => cases path
  | succ b ih =>
    obtain ⟨rfl, good⟩ := pr
    cases g with
    | call i => exact Fin.elim0 i
    | stop => cases path
    | loop p ty a body =>
      simp only [candidate] at path good ⊢
      split at path
      · rename_i live
        simp only [live, ↓reduceIte] at good ⊢
        cases path with
        | loop h =>
          cases good with
          | loop ok =>
            have recPath : Ready b (unfold (p r) ty
                (candidate r (push true Fin.elim0) (push (p r) Fin.elim0) body)) :=
              h.subst _ _
            have sub := ih ⟨candidate_unfold p ty body live, ok.unfolded _ _⟩ recPath
            have vis := recPath.visible
            simp only [erase_unfold] at sub vis
            exact wrapLoop sub vis
      · cases path
    | @choice _ _ m c ls ty next =>
      simp only [candidate] at path good ⊢
      split at path
      · rename_i live
        simp only [live, ↓reduceIte] at good ⊢
        cases good with
        | choice dist sil all =>
          let s := fun i => (ty i).base
          let f := fun i => erase (next i)
          let u := fun i => erase (candidate r Fin.elim0 Fin.elim0 (next i))
          have hd : Silent.Head (node c ls s f) c (menu ls s f) := .branch .branch
          have al : Silent.Aligned (Image r) (menu ls s f) (menu ls s u) :=
            align dist fun i => ⟨_, next i, _, ⟨rfl, all i⟩, rfl, rfl⟩
          by_cases send : r = c.sender
          · rw [show Loop.guard r c = .act .send c.receiver by simp [Loop.guard, send]]
            exact .send hd send (.head .branch) al
          by_cases recv : r = c.receiver
          · rw [show Loop.guard r c = .act .receive c.sender by simp [Loop.guard, recv, Ne.symm c.distinct]]
            exact .recv hd recv (.head .branch) al
          have idle : Loop.guard r c = .sum := by simp [Loop.guard, send, recv]
          rw [idle] at path ⊢
          cases path with
          | skip paths =>
            exact skip (f := f) (s := s) ⟨send, recv⟩ dist (sil idle) paths
              (fun i => ih ⟨rfl, all i⟩ (paths i))
      · cases path


theorem Projects.silent {g : Global n L k 0} {x : Local n L k 0}
    (pr : Projects r Fin.elim0 Fin.elim0 g x) :
    Silent.Projects r (erase g) (erase x) := by
  refine ⟨Image r, ⟨_, g, x, pr, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨_, h, _, ⟨rfl, good⟩, rfl, rfl⟩
  cases live : occurs r Fin.elim0 h with
  | false =>
    rw [candidate_absent h live]
    exact .absent (Recursive.absent h live) .end
  | true =>
    have empty : (Fin.elim0 : Fin 0 → Bool) = fun _ => false := funext fun i => Fin.elim0 i
    rw [empty] at live
    obtain ⟨_, path⟩ := ready h Fin.elim0 Fin.elim0 live good
    exact frontier ⟨rfl, good⟩ path

/-- Bisimulation on erased control. It does not observe variable identities,
    refinements, or the evolution of the knowledge contexts. -/
theorem Source.control_correspondence {g : Source n L} (h : g.Projectable) :
    ∃ (network : Fin n → Local n L 0 0),
      (∀ r, Projects r Fin.elim0 Fin.elim0 g.tree (network r)) ∧
      ∃ B, Silent.Bisimulation B ∧ B (erase g.tree) (fun r => erase (network r)) := by
  let network := fun r => Classical.choose (h r)
  have pr (r) : Projects r Fin.elim0 Fin.elim0 g.tree (network r) :=
    Classical.choose_spec (h r)
  exact ⟨network, pr, Silent.operational_correspondence (fun r => (pr r).silent)⟩

end Mpst.Refinement.Recursive
