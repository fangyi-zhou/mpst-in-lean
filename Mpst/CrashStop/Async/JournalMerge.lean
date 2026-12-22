import Mpst.CrashStop.Async.Semantics
import Mpst.Scoped.SyncSubtyping
import Mpst.Scoped.CoinductiveMerge

namespace Mpst.CrashStop.Async.Journal
open Scoped.Local
variable {n : Nat} {L S : Type}

abbrev Menu (n : Nat) (L S : Type) := Head (Fin n) (Option L) S (Local n L S)
abbrev Alt (n : Nat) (L S : Type) := Alternative (Option L) S (Local n L S)

def HasCrash (h : Menu n L S) := ∃ a ∈ h.alternatives, a.label = none

/-- Local types have distinct labels, no crash outputs and at least one
    ordinary input at each receive menu. -/
def Valid (h : Menu n L S) :=
  (h.alternatives.map Alternative.label).Nodup ∧
  match h with
  | .end => True
  | .choice .send .. => ¬ HasCrash h
  | .choice .receive .. => ∃ a ∈ h.alternatives, a.label ≠ none

def sees (t : Local n L S) (h : Menu n L S) := observes t h ∧ Valid h

theorem functional : Observe.Functional (sees (n := n) (L := L) (S := S)) :=
  fun _ _ _ h j => observes_functional h.1 j.1

/-- Definition 4.4 on live local types. The extra input labels cannot
    include crash. The reverse implication follows from input inclusion. -/
def Sub (s t : Local n L S) : Prop :=
  ∃ a b, sees s a ∧ sees t b ∧ (HasCrash a ↔ HasCrash b) ∧ Head.Sync Sub a b
coinductive_fixpoint monotonicity by
  intro left right more s t h
  obtain ⟨a,b,i,j,k,m⟩ := h
  exact ⟨a,b,i,j,k,m.mono (fun h => more _ _ h)⟩

variable {s t u : Local n L S} {a b : Menu n L S}

theorem Sub.heads (sub : Sub s t) (left : sees s a) (right : sees t b) :
    (HasCrash a ↔ HasCrash b) ∧ Head.Sync Sub a b := by
  rw [Sub.eq_1] at sub
  obtain ⟨_,_,l,r,ok⟩ := sub
  cases functional l left
  cases functional r right
  exact ok

theorem Sub.trans (h : Sub s t) (k : Sub t u) : Sub s u := by
  apply Sub.coinduct (fun s u => ∃ t, Sub s t ∧ Sub t u) ?_ s u ⟨t,h,k⟩
  rintro x z ⟨y,f,g⟩
  rw [Sub.eq_1] at f g
  obtain ⟨a,b,l,m,p,j⟩ := f
  obtain ⟨_,c,m',r,q,i⟩ := g
  cases functional m m'
  exact ⟨_,_,l,r,p.trans q,j.trans i (fun x y => ⟨_,x,y⟩)⟩

theorem Sub.structural (sub : Sub s t) : SyncSub observes observes s t := by
  apply SyncSub.coinduct _ _ Sub ?_ s t sub
  intro x y h
  rw [Sub.eq_1] at h
  obtain ⟨a,b,l,r,_,step⟩ := h
  exact ⟨a,b,l.1,r.1,step⟩

variable [DecidableEq L] {ts : List (Local n L S)}

abbrev Merge := FullMerge (sees (n := n) (L := L) (S := S))

/-- Agreement at every pair of menus reached by following common labels.
    This condition compares only the presence of recovery branches. -/
def Agree (s t : Local n L S) : Prop :=
  ∀ a b, sees s a → sees t b → (HasCrash a ↔ HasCrash b) ∧
    ∀ i ∈ a.alternatives, ∀ j ∈ b.alternatives, i.label = j.label → Agree i.next j.next
coinductive_fixpoint monotonicity by
  intro left right more s t h a b l r
  exact ⟨(h a b l r).1,fun i hi j hj eq => more _ _ ((h a b l r).2 i hi j hj eq)⟩

/-- Lemma 4.6 with agreement on the crash label along shared paths. -/
theorem lower (m : Merge ts t) (mem : s ∈ ts) (agree : Agree t s) : Sub t s := by
  apply Sub.coinduct (fun x y => HalfSub sees sees x y ∧ Agree x y) ?_ t s ⟨m.lower mem,agree⟩
  rintro x y ⟨sub,ok⟩
  obtain ⟨a,b,l,r,h⟩ := sub.heads
  rw [Agree.eq_1] at ok
  obtain ⟨cr,cont⟩ := ok a b l r
  refine ⟨a,b,l,r,cr,?_⟩
  cases h with
  | «end» => exact .end
  | send offers _ =>
    apply Head.Sync.send
    intro i hi
    obtain ⟨j,hj,eq,sorts,next⟩ := offers i hi
    exact ⟨j,hj,eq,sorts,next,cont i hi j hj eq⟩
  | receive accepts =>
    apply Head.Sync.receive
    intro j hj
    obtain ⟨i,hi,eq,sorts,next⟩ := accepts j hj
    exact ⟨i,hi,eq,sorts,next,cont i hi j hj eq.symm⟩

omit [DecidableEq L] in
theorem Sub.agree (sub : Sub s t) : Agree s t := by
  apply Agree.coinduct Sub ?_ s t sub
  intro x y h a b l r
  obtain ⟨cr,step⟩ := h.heads l r
  refine ⟨cr,?_⟩
  intro i hi j hj eq
  cases step with
  | «end» => cases hi
  | send offers =>
    obtain ⟨k,hk,label,_,next⟩ := offers i hi
    cases Alternative.eq_of_label r.2.1 hk hj (label.symm.trans eq)
    exact next
  | receive accepts =>
    obtain ⟨k,hk,label,_,next⟩ := accepts j hj
    cases Alternative.eq_of_label l.2.1 hk hi (label.symm.trans eq.symm)
    exact next

theorem lower_iff (m : Merge ts t) (mem : s ∈ ts) : Sub t s ↔ Agree t s :=
  ⟨Sub.agree,lower m mem⟩

end Mpst.CrashStop.Async.Journal
