import Mpst.Refinement.Runtime.Semantics

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k m : Nat} {L : Type} {s t : State n L} {e : Event n L}
  {d : Direction} {p : Fin n} {l : L} {b : Payload Nat} {x y : Endpoint n L}

private theorem loopStep {g : Scoped.Global (Fin n) L Base 1} {a h}
    (st : Silent.Step a g.unfold h) : Silent.Step a (.mu g) h := by
  cases st with
  | select hd p q sel =>
    cases hd with | branch ex => exact .select (.branch (.unfold ex)) p q sel
  | commute hd p q sub =>
    cases hd with | branch ex => exact .commute (.branch (.unfold ex)) p q sub

theorem Step.control (st : Step e s t) : Silent.Step e.control s.control t.control := by
  induction st with
  | @select k m Γ c ls ty next i =>
    exact .select (.branch .branch) rfl rfl
      (menu_pick ls (fun i => (ty i).base) (fun i => erase (next i)) i)
  | pass away _ ih | cross away _ ih =>
    exact .commute (.branch .branch) away.1 away.2 ih
  | resume => exact .select (.branch .branch) rfl rfl .here
  | loop _ ih =>
    simp only [State.control, erase_unfold] at ih
    exact loopStep ih

theorem Move.control (v : Move d p l b x y) :
    Silent.Visible d p l [b.ty.base] x.control y.control := by
  induction v with
  | @act k m ctx d p ls ty next i =>
    exact .act .branch (menu_pick ls (fun i => (ty i).base) (fun i => erase (next i)) i)
  | @skip k m ctx d p l b y ls ty next i _ ih =>
    exact .pre (.skip .branch (menu_pick ls (fun i => (ty i).base) (fun i => erase (next i)) i)) ih
  | loop _ ih =>
    simp only [advance, Endpoint.control, erase_unfold] at ih
    cases ih with
    | act ex sel => exact .act (.unfold ex) sel
    | pre pre a =>
      cases pre with | skip ex sel => exact .pre (.skip (.unfold ex) sel) a

theorem Sync.control {u v : Network n L} (h : Sync e u v) :
    Silent.Sync e.control (fun r => (u r).control) (fun r => (v r).control) :=
  ⟨h.send.control, h.recv.control, fun r p q => congrArg Endpoint.control (h.idle r ⟨p,q⟩)⟩

private structure AtHead (s : State n L) (c : Channel (Fin n))
    (bs : Silent.Menu (Fin n) L Base) : Prop where
  pick : ∀ {l sorts g}, Branches.Selects l sorts g bs →
    ∃ b t, sorts = [b.ty.base] ∧ Step (⟨c, l, b⟩ : Event n L) s t ∧ t.control = g
  pass : ∀ {l sorts g}, bs = .cons l sorts g .nil →
    ∃ u, State.control u = g ∧ ∀ {e : Event n L} {v}, Independent e c → Step e u v →
      ∃ t, Step e s t ∧ t.control = Silent.wrap c l sorts v.control


private theorem choiceHead {Γ : World n (Fin k)} {c : Channel (Fin n)}
    {ls : Fin (m+1) → L} {ty : Fin (m+1) → Refinement (Fin k)}
    {next : Fin (m+1) → Global n L (k+1) 0} :
    AtHead (.cursor Γ (.choice c ls ty next)) c
      (menu ls (fun i => (ty i).base) (fun i => erase (next i))) := by
  constructor
  · intro l sorts g sel
    obtain ⟨i, rfl, rfl, rfl⟩ := menu_index _ _ _ sel
    exact ⟨_, _, rfl, .select i, rfl⟩
  · intro l sorts g eq
    cases m with
    | zero =>
      simp only [menu] at eq
      cases eq
      exact ⟨after Γ c (ty 0) (next 0), rfl, fun away st => ⟨_, .pass away st, rfl⟩⟩
    | succ => simp [menu] at eq

private theorem head {u : Silent.Protocol (Fin n) L Base} {c l sorts f rest}
    (ex : Term.Exposes u (.branch c l sorts f rest)) (eq : u = s.control) :
    AtHead s c (.cons l sorts f rest) := by
  generalize eh : Term.branch c l sorts f rest = z at ex
  induction ex generalizing s with
  | «end» => cases eh
  | branch =>
    cases eh
    cases s with
    | hold e s =>
      simp only [State.control, Silent.wrap] at eq
      cases eq
      constructor
      · intro _ _ _ sel
        obtain ⟨rfl, rfl, rfl⟩ := Silent.singleton sel
        exact ⟨e.data, _, rfl, .resume, rfl⟩
      · intro _ _ _ en
        cases en
        exact ⟨s, rfl, fun away st => ⟨_, .cross away st, rfl⟩⟩
    | cursor Γ g =>
      cases g with
      | call i => exact Fin.elim0 i
      | stop | loop => cases eq
      | choice =>
        simp only [State.control, erase, node] at eq
        cases eq
        exact choiceHead
  | unfold _ ih =>
    cases s with
    | hold => cases eq
    | cursor Γ g =>
      cases g with
      | call i => exact Fin.elim0 i
      | stop | choice => cases eq
      | loop p ty a body =>
        simp only [State.control, erase] at eq
        cases eq
        have h := ih (s := .cursor (bindData Γ p ty) (unfold p ty body))
          (erase_unfold p ty body).symm eh
        constructor
        · intro _ _ _ sel
          obtain ⟨b, t, e, st, ctl⟩ := h.pick sel
          exact ⟨b, t, e, .loop st, ctl⟩
        · intro _ _ _ en
          obtain ⟨u, ctl, cross⟩ := h.pass en
          refine ⟨u, ctl, ?_⟩
          intro e v away st
          obtain ⟨t, step, ec⟩ := cross away st
          exact ⟨t, .loop step, ec⟩

theorem liftStep {a h} (move : Silent.Step a s.control h) :
    ∃ e t, Step e s t ∧ e.control = a ∧ t.control = h := by
  generalize hs : s.control = g at move
  induction move generalizing s with
  | @select g h c bs hd p q sel =>
    cases hd with
    | branch ex =>
      obtain ⟨b, t, eq, st, ctl⟩ := (head ex hs.symm).pick sel
      exact ⟨_, t, st, by cases a; simp_all [Event.control], ctl⟩
  | commute hd p q _ ih =>
    cases hd with
    | branch ex =>
      obtain ⟨u, eq, cross⟩ := (head ex hs.symm).pass rfl
      obtain ⟨e, v, st, rfl, ctl⟩ := ih eq
      obtain ⟨t, step, ec⟩ := cross ⟨p, q⟩ st
      exact ⟨e, t, step, rfl, by rw [ec, ctl]⟩

end Mpst.Refinement.Recursive
