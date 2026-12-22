import Mpst.CrashStop.Async

/- (*# CrashStop #*) -/
/- LMCS 2025, Lemmas 4.6 and 4.8. Peer 0 sends a (true) or b (false).
   The label none represents crash. All messages have empty payloads. -/

namespace Mpst.CrashStop.Async.Journal.Witness
open Scoped.Local

abbrev T := Local 3 Bool Unit
abbrev H := Menu 3 Bool Unit

def plain : T := .branch (.receive, 0) (some true) [] .end .nil
def handled : T := .branch (.receive, 0) (some true) [] .end (.cons none [] .end .nil)

-- The extra a in the first subtype changes the merge at the second input.
def onlyB : T := .branch (.receive, 0) (some false) [] .end .nil
def onlyA : T := .branch (.receive, 0) (some true) [] plain .nil
def both (u : T) : T := .branch (.receive, 0) (some false) [] .end (.cons (some true) [] u .nil)

def menu (x : T) : H := (headView x).getD .end

private theorem ended : sees (.end : T) .end := ⟨⟨_,.end,rfl⟩,by simp [Valid, Head.alternatives]⟩
private theorem seePlain : sees plain (menu plain) :=
  ⟨⟨_,.branch,rfl⟩,by simp [menu,headView,plain,Valid,Head.alternatives,Scoped.Branches.alternatives]⟩
private theorem seeHandled : sees handled (menu handled) :=
  ⟨⟨_,.branch,rfl⟩,by simp [menu,headView,handled,Valid,Head.alternatives,Scoped.Branches.alternatives]⟩
private theorem seeB : sees onlyB (menu onlyB) :=
  ⟨⟨_,.branch,rfl⟩,by simp [menu,headView,onlyB,Valid,Head.alternatives,Scoped.Branches.alternatives]⟩
private theorem seeA : sees onlyA (menu onlyA) :=
  ⟨⟨_,.branch,rfl⟩,by simp [menu,headView,onlyA,Valid,Head.alternatives,Scoped.Branches.alternatives]⟩
private theorem seeBoth (u : T) : sees (both u) (menu (both u)) :=
  ⟨⟨_,.branch,rfl⟩,by simp [menu,headView,both,Valid,Head.alternatives,Scoped.Branches.alternatives]⟩

private theorem singleEnd : Merge [.end] (.end : T) := by
  exact FullMerge.of_head (by simp) (fun _ => .end) (by simp [ended]) ended (by simp [MergeHeads])

private theorem pairEnd : Merge [.end,.end] (.end : T) := by
  exact FullMerge.of_head (by simp) (fun _ => .end) (by simp [ended]) ended (by simp [MergeHeads])

private theorem mergePair {x y z : T} (a : sees x (menu x)) (b : sees y (menu y)) (c : sees z (menu z))
    (h : MergeHeads (FullMerge sees) [menu x,menu y] (menu z)) : Merge [x,y] z :=
  FullMerge.of_head (by simp) menu (by simp [a,b]) c h

theorem mixed : Merge [handled,plain] handled := by
  apply mergePair seeHandled seePlain seeHandled
  simp [MergeHeads, MergeHeads.contributors, menu, headView, handled, plain,
    Head.alternatives, Scoped.Branches.alternatives, singleEnd, pairEnd]
  refine ⟨⟨⟨_,_,⟨rfl,rfl⟩,?_⟩,⟨_,_,⟨rfl,rfl⟩,?_⟩⟩,?_⟩ <;> simp [or_imp, and_imp, forall_and]

theorem incompatible : ¬ Sub handled plain := by
  intro h
  have bad := (h.heads seeHandled seePlain).1
  simp [HasCrash,menu,headView,handled,plain,Head.alternatives,Scoped.Branches.alternatives] at bad

private theorem singlePlain : Merge [plain] plain := by
  apply FullMerge.of_head (by simp) menu (by simp [seePlain]) seePlain
  simp [MergeHeads, MergeHeads.contributors, menu, headView, plain,
    Head.alternatives, Scoped.Branches.alternatives, singleEnd, and_imp, forall_and]
  exact ⟨_,_,⟨rfl,rfl⟩,by simp⟩

private theorem leftMerge : Merge [both handled,onlyA] (both handled) := by
  apply mergePair (seeBoth _) seeA (seeBoth _)
  simp [MergeHeads, MergeHeads.contributors, menu, headView, both, onlyA,
    Head.alternatives, Scoped.Branches.alternatives, singleEnd, mixed]
  refine ⟨⟨⟨_,_,⟨rfl,rfl⟩,?_⟩,⟨_,_,⟨rfl,rfl⟩,?_⟩⟩,?_⟩ <;> simp [or_imp, and_imp, forall_and]

private theorem rightMerge : Merge [onlyB,onlyA] (both plain) := by
  apply mergePair seeB seeA (seeBoth _)
  simp [MergeHeads, MergeHeads.contributors, menu, headView, both, onlyA, onlyB,
    Head.alternatives, Scoped.Branches.alternatives, singleEnd, singlePlain]
  refine ⟨⟨⟨_,_,⟨rfl,rfl⟩,?_⟩,⟨_,_,⟨rfl,rfl⟩,?_⟩⟩,?_⟩ <;> simp [or_imp, and_imp, forall_and]

private theorem endSub : Sub (.end : T) .end :=
  (Sub.eq_1 _ _).mpr ⟨_,_,ended,ended,Iff.rfl,.end⟩

private theorem plainSub : Sub plain plain := by
  refine (Sub.eq_1 _ _).mpr ⟨_,_,seePlain,seePlain,Iff.rfl,.receive ?_⟩
  intro i hi
  exact ⟨i,hi,rfl,rfl,by cases hi with | head => exact endSub | tail _ h => cases h⟩

private theorem extra : Sub (both handled) onlyB := by
  refine (Sub.eq_1 _ _).mpr ⟨_,_,seeBoth _,seeB,?_,.receive ?_⟩
  · simp [HasCrash,menu,headView,both,onlyB,Head.alternatives,Scoped.Branches.alternatives]
  · intro i hi
    cases hi with
    | head => exact ⟨_,.head _,rfl,rfl,endSub⟩
    | tail _ h => cases h

private theorem same : Sub onlyA onlyA := by
  refine (Sub.eq_1 _ _).mpr ⟨_,_,seeA,seeA,Iff.rfl,.receive ?_⟩
  intro i hi
  exact ⟨i,hi,rfl,rfl,by cases hi with | head => exact plainSub | tail _ h => cases h⟩

private theorem failure : ¬ Sub (both handled) (both plain) := by
  intro h
  cases (h.heads (seeBoth handled) (seeBoth plain)).2 with
  | receive accepts =>
    have bad := accepts ⟨some true,[],plain⟩ (by simp [Scoped.Branches.alternatives])
    simp [Scoped.Branches.alternatives, incompatible] at bad

/-- The two preorders genuinely differ on finite, ordinary input menus. -/
theorem strict_extension : Below handled plain ∧ ¬ Sub handled plain :=
  ⟨merge_below mixed (by simp),incompatible⟩

theorem lemma46_counterexample :
    Merge [handled,plain] handled ∧ plain ∈ [handled,plain] ∧ ¬ Sub handled plain :=
  ⟨mixed, by simp, incompatible⟩

def lhs (i : Bool) := if i then both handled else onlyA
def rhs (i : Bool) := if i then onlyB else onlyA

theorem lemma48_counterexample :
    Merge ([true,false].map lhs) (both handled) ∧ Merge ([true,false].map rhs) (both plain) ∧
    (∀ i, Sub (lhs i) (rhs i)) ∧ ¬ Sub (both handled) (both plain) :=
  ⟨leftMerge, rightMerge, by intro i; cases i; exact same; exact extra, failure⟩

open Protocol
def outer : Scoped.Channel (Fin 3) := ⟨2,0,by decide⟩
def inner : Scoped.Channel (Fin 3) := ⟨0,1,by decide⟩
def reliable (i : Fin 3) := i != 2
def withHandler : Global 3 Bool Unit 0 :=
  .branch inner (some true) [] .end (.cons none [] .end .nil)
def withoutHandler : Global 3 Bool Unit 0 :=
  .branch inner (some true) [] .end .nil

/-- Role 2 may crash. Role 0 is reliable, so coverage permits both
    continuations. Role 1 is uninvolved in the outer choice. -/
def source : Global 3 Bool Unit 0 :=
  .branch outer (some false) [] withHandler (.cons none [] withoutHandler .nil)

theorem source_checked : Committed.Checked reliable source := by
  refine ⟨rfl,by decide,rfl,?_⟩
  native_decide

def merged : T :=
  .mu (.branch (.receive,0) (some true) [] .end (.cons none [] .end .nil))

theorem actual_projection :
    project reliable 1 withHandler = some handled ∧
    project reliable 1 withoutHandler = some plain ∧
    project reliable 1 source = some merged := by native_decide

theorem projected_gap : Below merged plain ∧ ¬ Sub merged plain := by
  have seen : sees merged (menu handled) := ⟨⟨_,.unfold .branch,rfl⟩,seeHandled.2⟩
  have m : Merge [handled,plain] merged := by
    obtain ⟨ne,v,h,heads,out,ok⟩ := mixed.heads
    cases functional out seeHandled
    exact FullMerge.of_head ne v heads seen ok
  constructor
  · exact merge_below m (by simp)
  · intro sub
    exact incompatible ((Sub.eq_1 _ _).mpr ⟨_,_,seeHandled,seePlain,sub.heads seen seePlain⟩)

abbrev start := Committed.initialConfig reliable source
abbrev policy := fun i => reliable i = true
def events : List (Action 3 Bool Unit) := [.crash 2,.detect (channel outer)]

def down := mark (fun _ : Fin 3 => false) 2
abbrev residual := Scoped.Async.initial withoutHandler
def waiting : Runtime 3 Bool Unit 0 :=
  .branch (.pending outer 1) (some false) [] (Scoped.Async.initial withHandler)
    (.cons none [] residual .nil)

theorem unique_residual {f g} (run : Run (Committed.transition policy) events
    (fun _ => false,Scoped.Async.initial source) (f,g)) : f = down ∧ g = residual := by
  cases run with
  | @cons _ _ mid _ _ first rest =>
    obtain ⟨j,u⟩ := mid
    obtain ⟨step,eq⟩ := first
    have cut := (Committed.failure_iff.mp step).2.2.2
    have hu : u = waiting := Option.some.inj cut.symm
    change j = down at eq
    subst j u
    cases rest with
    | cons last done =>
      cases done
      obtain ⟨act,eq⟩ := last
      refine ⟨eq,?_⟩
      cases act with
      | action _ _ mv =>
        change Move .selectedOnly policy down (.detect (channel outer)) waiting g at mv
        generalize evt : Action.detect (Label := Bool) (SortName := Unit) (channel outer) = e at mv
        unfold waiting at mv
        cases mv with
        | recv | crash => cases evt
        | detect _ pos =>
          cases pos with
          | there next => cases next; rfl
        | pending _ bad => cases bad
        | selected other => exact (other (by rw [← evt]; rfl)).elim

/-- The crash selects the plain continuation. The uninvolved receiver
    keeps its merged type and cannot detect the reliable sender. -/
theorem reachable_gap :
    ∃ t, Run (Step policy) events start t ∧ Committed.Associated down residual t ∧
      t.endpoint 1 = some merged ∧
      ¬ Enabled policy t (.detect (channel inner)) ∧
      ∀ x, Committed.Exact down residual x →
        ¬ Implements t x := by
  have witness : (Replay.run reliable 2 start events).any
      (fun t => t.val.endpoint 1 == some merged && (t.val.endpoint 0).isSome) := by native_decide
  cases eq : Replay.run reliable 2 start events with
  | none => simp [eq] at witness
  | some result =>
    rw [eq] at witness
    change (_ && _) = true at witness
    obtain ⟨on,live⟩ := Bool.and_eq_true_iff.mp witness
    have same := eq_of_beq on
    obtain ⟨f,g,path,assoc,_⟩ := Committed.correspondence_run
      (Committed.initial_shape source_checked.handlers)
      (Committed.valid_initial.mpr ⟨source_checked.guarded,source_checked.distinct⟩)
      source_checked.exact.associated result.property
    obtain ⟨rfl,rfl⟩ := unique_residual path
    refine ⟨_,result.property,assoc,same,?_,?_⟩
    · rintro ⟨t,step⟩
      generalize result.val = s at step live
      cases step with
      | detect dead =>
        change s.endpoint 0 = none at dead
        simp [dead] at live
    · intro x exactX impl
      have other : x.endpoint 1 = some plain :=
        (exactX.projection 1 rfl).symm.trans (by native_decide)
      have rel := impl.roles 1
      rw [same,other] at rel
      cases rel with
      | some h => exact projected_gap.2 h.2

end Mpst.CrashStop.Async.Journal.Witness
