import Mpst.CrashStop.Async.Core.Semantics
import Mpst.Scoped.Subtyping.SyncSubtyping
import Mpst.Scoped.Merge.CoinductiveMerge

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
private theorem shared (l : sees s a) (r : sees t b) (step : Head.Sync Sub a b)
    {i j} (hi : i ∈ a.alternatives) (hj : j ∈ b.alternatives) (eq : i.label = j.label) :
    Sub i.next j.next := by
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

omit [DecidableEq L] in
theorem Sub.agree (sub : Sub s t) : Agree s t := by
  apply Agree.coinduct Sub ?_ s t sub
  intro x y h a b l r
  obtain ⟨cr,step⟩ := h.heads l r
  refine ⟨cr,?_⟩
  exact fun _ hi _ hj eq => shared l r step hi hj eq

theorem lower_iff (m : Merge ts t) (mem : s ∈ ts) : Sub t s ↔ Agree t s :=
  ⟨Sub.agree,lower m mem⟩

open MergeHeads (mem_contributors_iff)

/-- Lemma 4.7. A common lower bound forces every operand to have
    the same recovery status at the current menu. -/
theorem greatest (m : Merge ts t) (bounds : ∀ u ∈ ts, Sub s u) : Sub s t := by
  let rel := fun x y : Local n L S => ∃ ys, Merge ys y ∧ ∀ z ∈ ys, Sub x z
  apply Sub.coinduct rel ?_ s t ⟨_,m,bounds⟩
  rintro x y ⟨ys,merged,below⟩
  obtain ⟨ne,view,out,seen,result,aligned⟩ := merged.heads
  obtain ⟨first,mem⟩ := List.exists_mem_of_ne_nil _ ne
  have init := below first mem
  rw [Sub.eq_1] at init
  obtain ⟨h,_,hx,_⟩ := init
  have against (z) (hz : z ∈ ys) := (below z hz).heads hx (seen z hz)
  have present := List.mem_map_of_mem (f := view) mem
  have base := against first mem
  refine ⟨h,out,hx,result,?_⟩
  cases out with
  | «end» =>
    rw [show view first = .end from aligned _ present] at base
    cases base.2
    exact ⟨Iff.rfl,.end⟩
  | choice dir peer f rest =>
    obtain ⟨_,menus,cover,_,children⟩ := aligned
    obtain ⟨i,is,head,_⟩ := menus _ present
    have origin (j) (hj : j ∈ f :: rest) :
        ∃ z ∈ ys, ∃ k ∈ (view z).alternatives, k.label = j.label ∧ k.sorts = j.sorts := by
      obtain ⟨nonempty,sorts,_⟩ := children j hj
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨_,inList,found,eq⟩ := mem_contributors_iff.mp hk
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inList
      exact ⟨z,hz,k,found,eq,sorts k hk⟩
    have next (i : Alt n L S) (hi : i ∈ h.alternatives) (j) (hj : j ∈ f :: rest)
        (eq : i.label = j.label) : rel i.next j.next := by
      refine ⟨_,(children j hj).2.2,?_⟩
      intro v hv
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,inList,found,label⟩ := mem_contributors_iff.mp hk
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inList
      exact shared hx (seen z hz) (against z hz).2 hi found (eq.trans label.symm)
    constructor
    · constructor
      · intro crash
        obtain ⟨k,hk,none⟩ := base.1.mp crash
        obtain ⟨j,hj,eq⟩ := cover _ present _ hk
        exact ⟨j,hj,eq.symm.trans none⟩
      · rintro ⟨j,hj,none⟩
        obtain ⟨z,hz,k,hk,eq,_⟩ := origin j hj
        exact (against z hz).1.mpr ⟨k,hk,eq.trans none⟩
    · rw [head] at base
      cases base.2 with
      | send offers =>
        apply Head.Sync.send
        intro a ha
        obtain ⟨k,hk,eq,sorts,_⟩ := offers _ ha
        have found : k ∈ (view first).alternatives := by rw [head]; exact hk
        obtain ⟨j,hj,label⟩ := cover _ present _ found
        have pos := mem_contributors_iff.mpr ⟨_,present,found,label⟩
        exact ⟨j,hj,eq.trans label,sorts.trans ((children j hj).2.1 k pos),next a ha j hj (eq.trans label)⟩
      | receive =>
        apply Head.Sync.receive
        intro j hj
        obtain ⟨z,hz,k,hk,eq,sorts⟩ := origin j hj
        have sub := (against z hz).2
        generalize view z = other at sub hk
        cases sub with
        | receive accepts =>
          obtain ⟨a,ha,label,sigEq,_⟩ := accepts k hk
          exact ⟨a,ha,eq.symm.trans label,sorts.symm.trans sigEq,next a ha j hj (label.symm.trans eq)⟩

/-- Lemma 4.8 with the repaired lower-bound condition on the left family only. -/
theorem monotone {ss : List (Local n L S)} (left : Merge ss s) (right : Merge ts t)
    (agree : ∀ x ∈ ss, Agree s x) (pointwise : ∀ y ∈ ts, ∃ x ∈ ss, Sub x y) : Sub s t := by
  apply greatest right
  intro y hy
  obtain ⟨x,hx,sub⟩ := pointwise y hy
  exact (lower left hx (agree x hx)).trans sub

theorem monotone_indexed {I : Type} (indices : List I) (f g : I → Local n L S)
    (left : Merge (indices.map f) s) (right : Merge (indices.map g) t)
    (agree : ∀ i ∈ indices, Agree s (f i)) (pointwise : ∀ i ∈ indices, Sub (f i) (g i)) :
    Sub s t := by
  apply monotone left right
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact agree i hi
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact ⟨_,List.mem_map_of_mem hi,pointwise i hi⟩

end Mpst.CrashStop.Async.Journal
