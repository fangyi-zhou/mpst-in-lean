import Mpst.Connection.Menu
import Mpst.Connection.Binding
import Mpst.Connection.Correspondence

namespace Mpst.Connection.Choreography

variable {n d : Nat} {L : Type} {r : Fin n} {δ : Fin d → Bool}
  {a b : Interaction n L} {g u : Global n L d} {bs : Alternatives n L d}
  {α : Fin n → Bool} {p : Port n L} {v t : Local n L d}

def afterArm (α : Fin n → Bool) (bs : Alternatives n L d) (a : Interaction n L) :=
  match bs with
  | .nil => fun r => α r || pair a r
  | .cons .. => pair a

structure Legal (α : Fin n → Bool) (a : Interaction n L) (bs : Alternatives n L d)
    (b : Interaction n L) (u : Global n L d) : Prop where
  sender : b.link.sender = a.link.sender
  active : α b.link.sender
  close : ∀ c, b = .disconnect c → α c.receiver ∧ bs = .nil
  more : enabled (afterArm α bs b) u

private theorem later {s : Fin n} (ok : enabledRest s bs)
    (sel : Scoped.Branches.Selects b [] u bs) :
    selectable s b ∧ enabled (pair b) u := by
  induction sel with
  | here => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem legal (ok : enabled α (.branch () a [] g bs))
    (sel : Scoped.Branches.Selects b [] u (.cons a [] g bs)) : Legal α a bs b u := by
  obtain ⟨active,h⟩ := Bool.and_eq_true_iff.mp ok
  cases bs with
  | nil =>
    cases sel with
    | there bad => cases bad
    | here =>
      obtain ⟨close,more⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨rfl,active,by rintro c rfl; exact ⟨close,rfl⟩,more⟩
  | cons i args j tail =>
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp h
    have check : selectable a.link.sender b ∧ enabled (pair b) u := by
      cases sel with
      | here => exact Bool.and_eq_true_iff.mp both
      | there sub => exact later rest sub
    have eq : b.link.sender = a.link.sender := by
      have h := check.1
      cases b <;> simp_all [selectable]
    refine ⟨eq, eq.symm ▸ active, ?_, check.2⟩
    rintro c rfl; have := check.1; contradiction

theorem silent_port (miss : b.port r = none) : pair b r = false := by
  cases b <;> simp only [Interaction.port, Event.port, pair, Interaction.link] at * <;>
    (repeat' split at miss) <;> simp_all

theorem Legal.input (h : Legal α a bs b u) (off : α r = false)
    (port : b.port r = some p) : p.inputPeer ≠ none := by
  have active := h.active
  have close := h.close
  cases b <;> simp only [Interaction.port, Event.port, Interaction.link] at * <;>
    (repeat' split at port) <;> simp_all <;> subst p <;> simp [Port.inputPeer]

theorem arm_head {x : Local n L d} (h : Arm r δ b u = some x) (hd : Head x p v) :
    b.port r = some p ∨ (b.port r = none ∧ projectAt r δ u = some x) := by
  unfold Arm prefixAt at h
  split at h
  · exact .inr ⟨by assumption,h⟩
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    change Scoped.Branches.Selects _ _ _ _ at hd
    cases hd with
    | here => exact .inl (by assumption)
    | there z => cases z

theorem head_arm (proj : projectAt r δ (.branch () a [] g bs) = some t) (hd : Head t p v) :
    ∃ b u x, Scoped.Branches.Selects b [] u (.cons a [] g bs) ∧
      Arm r δ b u = some x ∧ Head x p v := by
  obtain ⟨ts,h,shape⟩ := projected_menu proj
  obtain ⟨f,j⟩ := alternatives h
  rcases shape with same | ⟨_,_,_,back⟩
  · obtain ⟨x,m,e⟩ := f .here
    exact ⟨_,_,x,.here,e,(same _ m).symm ▸ hd⟩
  obtain ⟨b,u,sel,e⟩ := j _ (back hd)
  exact ⟨_,_,_,sel,e,Scoped.Branches.Selects.here⟩

private theorem smaller {ts : Alternatives n L d} (sel : Scoped.Branches.Selects b [] u ts) :
    sizeOf u < sizeOf ts := by
  induction sel <;> simp <;> omega

theorem disabled_input {g : Global n L d} {α : Fin n → Bool} {t : Local n L d} (en : enabled α g) (off : α r = false)
    (proj : projectAt r δ g = some t) (hd : Head t p v) : p.inputPeer ≠ none := by
  cases g with
  | «end» | var => cases proj; contradiction
  | mu body =>
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp proj
    cases h
    cases x with
    | var i => cases i using Fin.cases <;> simp [BinderPolicy.close, Head] at hd
    | _ => contradiction
  | branch s a args g bs =>
    cases s
    have nil : args = [] := by cases args with | nil => rfl | cons z _ => cases z
    subst args
    obtain ⟨b,u,x,sel,h,head⟩ := head_arm proj hd
    have ok := legal en sel
    rcases arm_head h head with port | ⟨miss,more⟩
    · exact ok.input off port
    exact disabled_input ok.more (by cases bs <;> simp [afterArm, off, silent_port miss]) more head
termination_by sizeOf g
decreasing_by subst_vars; have := smaller sel; simp at *; omega

theorem nonchooser (en : enabled α (.branch () a [] g bs)) (ne : r ≠ a.link.sender)
    (choice : bs ≠ .nil) (proj : projectAt r δ (.branch () a [] g bs) = some t)
    (hd : Head t p v) : p.inputPeer ≠ none := by
  obtain ⟨b,u,x,sel,h,head⟩ := head_arm proj hd
  have ok := legal en sel
  rcases arm_head h head with port | ⟨miss,more⟩
  · have ns : r ≠ b.link.sender := ok.sender.symm ▸ ne
    have close := ok.close
    cases b <;> simp only [Interaction.port, Event.port, Interaction.link] at * <;>
      (repeat' split at port) <;> simp_all <;> subst p <;> simp [Port.inputPeer]
  exact disabled_input ok.more (by cases bs <;> simp_all [afterArm, silent_port miss]) more head

variable {x y : Local n L 0} {τ : Fin d → Local n L 0}

def Same (x y : Local n L 0) :=
  ∀ ⦃p z⦄, LocalStep p x z ↔ LocalStep p y z

theorem Same.refl (x : Local n L 0) : Same x x := fun _ _ => Iff.rfl
theorem Same.symm (h : Same x y) : Same y x := fun p z => (@h p z).symm
theorem Same.trans {z : Local n L 0} (f : Same x y) (h : Same y z) : Same x z :=
  fun p z => Iff.trans (@f p z) (@h p z)

def Waiting (x : Local n L 0) :=
  ∀ ⦃p z⦄, LocalStep p x z → p.inputPeer ≠ none

def Uniform (x : Local n L 0) :=
  ∀ ⦃p u q v⦄, LocalStep p x u → LocalStep q x v → p.inputPeer = q.inputPeer

/-- Only a role disabled by a choice can retain additional input alternatives.
    An unguarded jump remembers the control at entry to its binder. -/
def FitsControl (active : Bool) (δ : Fin d → Bool) (τ : Fin d → Local n L 0)
    (t : Local n L d) (x : Local n L 0) :=
  Same (t.substitute τ) x ∨
    active = false ∧ Waiting x ∧ Uniform x ∧
    (Dropped δ t ∨ ∃ p v, t = .branch () p [] v .nil ∧ LocalStep p x (v.substitute τ))

theorem FitsControl.change {active} (fit : FitsControl active δ τ t x) (eq : Same x y) :
    FitsControl active δ τ t y := by
  rcases fit with same | ⟨off,wait,uniform,keep⟩
  · exact .inl (same.trans eq)
  refine .inr ⟨off, fun _ _ h => wait (eq.mpr h),
    fun _ _ _ _ h j => uniform (eq.mpr h) (eq.mpr j), ?_⟩
  rcases keep with drop | ⟨p,v,h,step⟩
  · exact .inl drop
  exact .inr ⟨p,v,h,eq.mp step⟩

theorem subst_select {ts : Scoped.Branches Unit (Port n L) Empty d}
    (sel : Scoped.Branches.Selects p [] v ts) :
    Scoped.Branches.Selects p [] (v.substitute τ) (ts.substitute τ) := by
  induction sel with
  | here => exact .here
  | there _ ih => exact .there ih

theorem unsubst_select {A : Type} {ts : Scoped.Branches Unit A Empty d}
    {env : Fin d → Scoped.Term Unit A Empty 0} {a w}
    (sel : Scoped.Branches.Selects a [] w (ts.substitute env)) :
    ∃ t, Scoped.Branches.Selects a [] t ts ∧ w = t.substitute env := by
  cases ts with
  | nil => cases sel
  | cons b args u us =>
    cases sel with
    | here => exact ⟨_,.here,rfl⟩
    | there h =>
      obtain ⟨t,pos,eq⟩ := unsubst_select (ts := us) h
      exact ⟨_,.there pos,eq⟩

theorem FitsControl.head {active} (fit : FitsControl active δ τ t x)
    (hd : Head t p v) : LocalStep p x (v.substitute τ) := by
  rcases fit with same | ⟨_,_,_,drop | ⟨q,u,rfl,step⟩⟩
  · apply (@same p _).mp
    cases t with
    | branch s a args b bs =>
      cases s
      exact .choose (subst_select (ts := .cons a args b bs) hd)
    | _ => contradiction
  · rcases drop with rfl | ⟨_,rfl,_⟩ <;> contradiction
  · change Scoped.Branches.Selects _ _ _ _ at hd
    cases hd with
    | here => exact step
    | there z => cases z

theorem head_of_step (branch : ∃ a u us, t = .branch () a [] u us)
    (step : LocalStep p (t.substitute τ) y) : ∃ v, Head t p v ∧ y = v.substitute τ := by
  obtain ⟨a,u,us,rfl⟩ := branch
  cases step with
  | choose sel => exact unsubst_select (ts := .cons a [] u us) sel

theorem head_branch (hd : Head t p v) : ∃ a u us, t = .branch () a [] u us := by
  cases t with
  | branch s a args u us =>
    cases s
    cases args with
    | nil => exact ⟨_,_,_,rfl⟩
    | cons z _ => cases z
  | _ => contradiction

theorem FitsControl.skip (en : enabled α (.branch () a [] g bs))
    (proj : projectAt r δ (.branch () a [] g bs) = some t)
    (fit : FitsControl (α r) δ τ t x)
    (sel : Scoped.Branches.Selects b [] u (.cons a [] g bs))
    (miss : b.port r = none) (sub : projectAt r δ u = some v) :
    FitsControl (afterArm α bs b r) δ τ v x := by
  have arm : Arm r δ b u = some v := by simp [Arm, prefixAt, miss, sub]
  have eq (h : v = t) : FitsControl (afterArm α bs b r) δ τ v x := by
    subst v
    rcases fit with same | ⟨off,rest⟩
    · exact .inl same
    · exact .inr ⟨by cases bs <;> simp [afterArm, silent_port miss, off],rest⟩
  by_cases nil : bs = .nil
  · subst bs
    cases sel with
    | there z => cases z
    | here =>
      obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp proj
      obtain ⟨vs,hvs,hm⟩ := Option.bind_eq_some_iff.mp rest
      cases hvs
      cases hm
      exact eq (Option.some.inj (arm.symm.trans hw))
  have ne : r ≠ a.link.sender := by
    rw [← (legal en sel).sender]
    have h := silent_port miss
    simp [pair] at h
    exact h.1
  obtain ⟨ts,h,shape⟩ := projected_menu proj
  obtain ⟨w,mem,hw⟩ := (alternatives h).1 sel
  have same := Option.some.inj (arm.symm.trans hw)
  subst w
  rcases shape with common | ⟨retain,hom,⟨q,z,hd⟩,_⟩
  · exact eq (common _ mem)
  have wait : Waiting x ∧ Uniform x := by
    rcases fit with same | ⟨_,wait,uni,_⟩
    · have inv {p y} (step : LocalStep p x y) := head_of_step (head_branch hd) ((@same p y).mpr step)
      constructor
      · intro p y step
        exact nonchooser en ne nil proj (inv step).choose_spec.1
      · intro p y j k one two
        exact hom (inv one).choose_spec.1 (inv two).choose_spec.1
    · exact ⟨wait,uni⟩
  refine .inr ⟨by cases bs <;> simp_all only [afterArm, silent_port miss, ne_eq, not_true_eq_false],
    wait.1,wait.2,?_⟩
  rcases retain _ mem with drop | ⟨p,v,e,pos⟩
  · exact .inl drop
  exact .inr ⟨p,v,e,fit.head pos⟩

end Mpst.Connection.Choreography
