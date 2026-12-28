import Mpst.Silent.Association

namespace Mpst.Silent
open Scoped

variable {R L S : Type}

abbrev Options (R L S : Type) := Branches (Guard R) L S 0

/-- Match finite menus by label and sort signature, independent of order. -/
structure Aligned (P : Rel R L S) (bs : Menu R L S) (ts : Options R L S) : Prop where
  globalLabels : bs.labels.Nodup
  localLabels : ts.labels.Nodup
  project : ∀ {l s g}, Branches.Selects l s g bs →
    ∃ y, Branches.Selects l s y ts ∧ P g y
  origin : ∀ {l s y}, Branches.Selects l s y ts → ∃ g, Branches.Selects l s g bs

inductive Exposed (x : Endpoint R L S) (guard : Guard R) : Options R L S → Prop where
  | head : Term.Exposes x (.branch guard l s y rest) → Exposed x guard (.cons l s y rest)

def Productive (x : Endpoint R L S) := ∃ d p k s y, Visible d p k s x y

/-- Pairwise compatibility, with a real action in each alternative to
    exclude vacuous compatibility with end or a silent loop. -/
structure Family (ts : Options R L S) : Prop where
  live : ∀ {l s x}, Branches.Selects l s x ts → Productive x
  apart : ∀ {l s x k t y}, Branches.Selects l s x ts → Branches.Selects k t y ts →
    l ≠ k → Compatible x y

/-- Structural projection unfolds binders at the head. The inductive part
    only traverses actions of other roles. -/
inductive ProjectFront (r : R) (P : Rel R L S) : Rel R L S where
  | absent : (¬ Occurs r g) → Term.Exposes x .end → ProjectFront r P g x
  | send : Head g c bs → r = c.sender → Exposed x (.act .send c.receiver) ts →
      Aligned P bs ts → ProjectFront r P g x
  | recv : Head g c bs → r = c.receiver → Exposed x (.act .receive c.sender) ts →
      Aligned P bs ts → ProjectFront r P g x
  | skip : Head g c bs → Outside r c → Exposed x .phi ts → Family ts →
      Aligned (fun _ _ => True) bs ts →
      (∀ {l s h y}, Branches.Selects l s h bs → Branches.Selects l s y ts →
        ProjectFront r P h y) → ProjectFront r P g x

def Projects (r : R) (g : Protocol R L S) (x : Endpoint R L S) :=
  ∃ P : Rel R L S, P g x ∧ ∀ {h y}, P h y → ProjectFront r P h y

/-- One-step coverage. Silent prefixes disappear before the action,
    so the continuation itself must be retained. -/
structure Covers (x y : Endpoint R L S) : Prop where
  lift : ∀ {d p k s z}, Visible d p k s y z → Visible d p k s x z
  reflect : ∀ {d p k s z}, Visible d p k s x z →
    Visible d p k s y z ∨ (d = .receive ∧ (∃ j t u, Visible .receive p j t y u) ∧
      ∀ {t u}, ¬ Visible .receive p k t y u)

variable {x y z : Endpoint R L S} {g : Protocol R L S} {ts : Options R L S}
  {bs : Menu R L S} {P : Rel R L S} {r : R}

theorem Covers.trans (h : Covers x y) (i : Covers y z) : Covers x z := by
  refine ⟨fun v => h.lift (i.lift v), ?_⟩
  intro d p k s u v
  rcases h.reflect v with w | ⟨rfl, ⟨_, _, _, w⟩, no⟩
  · exact i.reflect w
  · refine .inr ⟨rfl, ?_, fun a => no (i.lift a)⟩
    rcases i.reflect w with a | ⟨_, b, _⟩
    · exact ⟨_, _, _, a⟩
    · exact b

theorem Exposed.phi {d p k s} (e : Exposed x .phi ts) :
    Visible d p k s x z ↔ ∃ l t y, Branches.Selects l t y ts ∧ Visible d p k s y z := by
  cases e with
  | head h =>
    refine ⟨fun v => v.at_phi h, ?_⟩
    rintro ⟨_, _, _, sel, v⟩
    exact .pre (.skip h sel) v

theorem Family.covers {l s} (f : Family ts) (e : Exposed x .phi ts)
    (sel : Branches.Selects l s y ts) (nd : ts.labels.Nodup) : Covers x y := by
  refine ⟨fun v => e.phi.mpr ⟨_, _, _, sel, v⟩, ?_⟩
  intro d p k t u v
  obtain ⟨i, a, b, pick, w⟩ := e.phi.mp v
  by_cases eq : i = l
  · subst i
    have same {i a b l s y} {ts : Options R L S} (pick : Branches.Selects i a b ts)
        (sel : Branches.Selects l s y ts) (h : i = l) (nd : ts.labels.Nodup) : b = y := by
      subst l
      induction pick with
      | here =>
        cases sel with
        | here => rfl
        | there h => exact ((List.nodup_cons.mp nd).1 h.mem_labels).elim
      | there h ih =>
        cases sel with
        | here => exact ((List.nodup_cons.mp nd).1 h.mem_labels).elim
        | there j => exact ih (List.nodup_cons.mp nd).2 j
    exact .inl (same pick sel rfl nd ▸ w)
  · obtain ⟨_, _, _, _, _, a'⟩ := f.live sel
    have c : Compatible b y := f.apart pick sel eq
    obtain ⟨rfl, rfl, rfl, _⟩ := c w a'
    exact .inr ⟨rfl, ⟨_, _, _, a'⟩, fun b => (c w b).2.2.2 rfl⟩

theorem Aligned.offers {d p} (a : Aligned P bs ts) (e : Exposed y (.act d p) ts)
    (c : Covers x y) : Offers P d p bs x := by
  cases e with
  | head h =>
    constructor
    · intro k s g sel
      obtain ⟨_, j, _⟩ := a.project sel
      exact ⟨_, c.lift (.act h j)⟩
    · intro k s g z sel v
      obtain ⟨u, j, next⟩ := a.project sel
      rcases c.reflect v with w | ⟨rfl, _, no⟩
      · have eq := (w.at_act h).2.2.unique j a.localLabels
        exact eq.symm ▸ next
      · exact (no (.act h j)).elim
    · intro e q k s z v
      rcases c.reflect v with w | ⟨rfl, ⟨_, _, _, w⟩, _⟩
      · obtain ⟨hd, hp, j⟩ := w.at_act h
        exact ⟨hd, hp, fun _ => a.origin j⟩
      · obtain ⟨rfl, hp, _⟩ := w.at_act h
        exact ⟨rfl, hp, nofun⟩

theorem ProjectFront.front (t : ProjectFront r P g y) (c : Covers x y) : Front r P g x := by
  induction t with
  | absent no e =>
    apply Front.absent no
    intro d p k s z v
    rcases c.reflect v with w | ⟨_, ⟨_, _, _, w⟩, _⟩ <;> exact w.at_end e
  | send hd eq e a => exact .send hd eq (a.offers e c)
  | recv hd eq e a => exact .recv hd eq (a.offers e c)
  | @skip _ _ bs _ ts hd out e f a _ ih =>
    have cover {l s h} (sel : Branches.Selects l s h _) := c.trans (f.covers e sel a.localLabels)
    refine .skip hd out ?_ ?_
    · intro p k s z v
      have all {l t g} (sel : Branches.Selects l t g bs) :
          ∃ u, Branches.Selects l t u ts ∧ Visible .send p k s u z := by
        obtain ⟨u, pick, _⟩ := a.project sel
        rcases (cover pick).reflect v with w | ⟨bad, _⟩
        · exact ⟨_, pick, w⟩
        · cases bad
      cases hd with
      | @branch l t g rest _ =>
        cases rest with
        | nil => exact ⟨_, _, _, rfl⟩
        | cons =>
          obtain ⟨_, left, vl⟩ := all .here
          obtain ⟨_, right, vr⟩ := all (.there .here)
          have ne := (List.nodup_cons.mp a.globalLabels).1
          exact ((f.apart left right (fun eq => ne (by rw [eq]; exact List.mem_cons_self)) vl vr).2.2.2 rfl).elim
    · intro l s h sel
      obtain ⟨_, pick, _⟩ := a.project sel
      exact ih sel pick (cover pick)

theorem Projects.related (h : Projects r g x) : Related r g x := by
  obtain ⟨P, t, closed⟩ := h
  exact ⟨P, t, fun u => (closed u).front ⟨id, fun v => .inl v⟩⟩

end Mpst.Silent
