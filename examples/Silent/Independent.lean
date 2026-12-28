import Mpst.Silent

namespace Mpst.Silent.Independent
open Scoped

abbrev R := Fin 4
abbrev E := Endpoint R Bool Unit
abbrev G := Protocol R Bool Unit

def ab : Channel R := ⟨0, 1, by decide⟩
def cd : Channel R := ⟨2, 3, by decide⟩
def loop : G := .mu (.branch ab false [] (.branch cd true [] (.var 0) .nil) .nil)
def tailG : G := wrap cd true [] loop

def first (d : Direction) (p : R) : E :=
  .mu (.branch (.act d p) false [] (.branch .phi true [] (.var 0) .nil) .nil)
def tailE (d : Direction) (p : R) : E := .branch .phi true [] (first d p) .nil
def second (d : Direction) (p : R) : E :=
  .mu (.branch .phi false [] (.branch (.act d p) true [] (.var 0) .nil) .nil)
def net : Network R Bool Unit := fun r =>
  if r = 0 then first .send 1 else if r = 1 then first .receive 0
  else if r = 2 then second .send 3 else second .receive 2

theorem start : Head loop ab (.cons false [] tailG .nil) := .branch (.unfold .branch)
theorem tailHead : Head tailG cd (.cons true [] loop .nil) := .branch .branch

theorem left {r d p} (out : Outside r cd)
    (side : (r = ab.sender ∧ d = .send ∧ p = ab.receiver) ∨
      (r = ab.receiver ∧ d = .receive ∧ p = ab.sender)) : Projects r loop (first d p) := by
  let P : Rel R Bool Unit := fun g x => g = tailG ∧ x = tailE d p
  have e : Term.Exposes (first d p) (.branch (.act d p) false [] (tailE d p) .nil) :=
    .unfold .branch
  let Q : Rel R Bool Unit := fun g x => (g = loop ∧ x = first d p) ∨ P g x
  have init : ProjectFront r Q loop (first d p) := by
    rcases side with ⟨eq, rfl, rfl⟩ | ⟨eq, rfl, rfl⟩
    · exact .send start eq (.head e) (.one (.inr ⟨rfl, rfl⟩))
    · exact .recv start eq (.head e) (.one (.inr ⟨rfl, rfl⟩))
  refine ⟨Q, .inl ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact init
  · exact .silent tailHead out .branch ⟨_, _, _, _, _, .act e .here⟩ init

theorem right {r d p} (out : Outside r ab)
    (side : (r = cd.sender ∧ d = .send ∧ p = cd.receiver) ∨
      (r = cd.receiver ∧ d = .receive ∧ p = cd.sender)) : Projects r loop (second d p) := by
  let P : Rel R Bool Unit := fun g x => g = loop ∧ x = second d p
  refine ⟨P, ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  have e : Term.Exposes (second d p)
      (.branch .phi false [] (.branch (.act d p) true [] (second d p) .nil) .nil) := .unfold .branch
  refine .silent start out e ⟨_, _, _, _, _, .act .branch .here⟩ ?_
  rcases side with ⟨eq, rfl, rfl⟩ | ⟨eq, rfl, rfl⟩
  · exact .send tailHead eq (.head .branch) (.one ⟨rfl, rfl⟩)
  · exact .recv tailHead eq (.head .branch) (.one ⟨rfl, rfl⟩)

theorem projected (r : R) : Projects r loop (net r) := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases cases4 r with rfl | rfl | rfl | rfl <;> simp [net]
  · exact left (by unfold Outside; decide) (.inl ⟨rfl, rfl, rfl⟩)
  · exact left (by unfold Outside; decide) (.inr ⟨rfl, rfl, rfl⟩)
  · exact right (by unfold Outside; decide) (.inl ⟨rfl, rfl, rfl⟩)
  · exact right (by unfold Outside; decide) (.inr ⟨rfl, rfl, rfl⟩)

example : ∃ B, Bisimulation B ∧ B loop net := operational_correspondence projected

def foo : Communication R Bool Unit := ⟨0, 1, by decide, false, []⟩
def bar : Communication R Bool Unit := ⟨2, 3, by decide, true, []⟩

def nextNet : Network R Bool Unit := fun r =>
  if r = 0 then tailE .send 1 else if r = 1 then tailE .receive 0 else net r

theorem fooFirst : Sync foo net nextNet := by
  refine ⟨.act (.unfold .branch) .here, .act (.unfold .branch) .here, ?_⟩
  intro r p q
  simp [foo] at p q
  simp [nextNet, p, q]

theorem again : Sync foo nextNet nextNet :=
  ⟨.pre (.skip .branch .here) (.act (.unfold .branch) .here),
   .pre (.skip .branch .here) (.act (.unfold .branch) .here), fun _ _ _ => rfl⟩

theorem barFirst : Sync bar net net :=
  ⟨.pre (.skip (.unfold .branch) .here) (.act .branch .here),
   .pre (.skip (.unfold .branch) .here) (.act .branch .here), fun _ _ _ => rfl⟩

theorem repeatSync {a} {x : Network R Bool Unit} (step : Sync a x x) (k : Nat) :
    Run Sync (List.replicate k a) x x := by
  induction k with
  | zero => exact .empty
  | succ _ ih => rw [List.replicate_succ]; exact .cons step ih

/-- Either pair may advance arbitrarily far without the other. -/
theorem independent (k : Nat) :
    (∃ g, Run Step (List.replicate k bar) loop g ∧ Associated g net) ∧
    (∃ g, Run Step (foo :: List.replicate k foo) loop g ∧ Associated g nextNet) := by
  have init : Associated loop net := fun r => (projected r).related
  exact ⟨init.reverse_run (repeatSync barFirst k),
    init.reverse_run (.cons fooFirst (repeatSync again k))⟩

end Mpst.Silent.Independent
