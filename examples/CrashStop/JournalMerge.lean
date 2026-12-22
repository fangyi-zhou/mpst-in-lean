import Mpst.CrashStop.Async.JournalBridge

/- (*# CrashStop #*) -/
/- LMCS 2025, Lemmas 4.6 and 4.8. Peer 0 sends a (true) or b (false).
   The label none represents crash. All messages have empty payloads. -/

namespace Mpst.CrashStop.Async.Journal.Witness
open Scoped.Local

abbrev T := Local 2 Bool Unit
abbrev H := Menu 2 Bool Unit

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

end Mpst.CrashStop.Async.Journal.Witness
