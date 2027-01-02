import Mpst.Refinement.Erasure.Projection

namespace Mpst.Refinement.Recursive
open Scoped
namespace Basic

variable {n d k m : Nat} {L : Type}
abbrev B (n : Nat) (L : Type) := Alts (Direction × Fin n) L

def append : B n L d → B n L d → B n L d
  | .nil, ys => ys
  | .cons l s x xs, ys => .cons l s x (append xs ys)

theorem append_labels (xs ys : B n L d) :
    (append xs ys).labels = xs.labels ++ ys.labels := by
  cases xs with
  | nil => rfl
  | cons _ _ _ xs => simp [append, Branches.labels, append_labels xs ys]

/-- Disjoint receive menus at the same peer. -/
inductive Apart : T n L d → T n L d → Prop where
  | recv {p : Fin n} {l s x xs j t y ys}
      (disjoint : ∀ a ∈ l :: xs.labels, ∀ b ∈ j :: ys.labels, a ≠ b) :
      Apart (.branch (.receive, p) l s x xs) (.branch (.receive, p) j t y ys)

variable {x y z u : T n L d}

theorem Apart.symm (a : Apart x y) : Apart y x := by
  cases a with | recv ne => exact .recv fun _ hb _ ha => Ne.symm (ne _ ha _ hb)

variable [DecidableEq L]

/-- Remove the matching peer alternative once, retaining the order of
    all unmatched labels. -/
def extract (l : L) : B n L d → Option (List Base × T n L d × B n L d)
  | .nil => none
  | .cons j s x xs =>
    if l = j then some (s, x, xs)
    else (extract l xs).map fun (t, y, ys) => (t, y, .cons j s x ys)

mutual
  /-- Chapter 2 full merge on distinct-label menus. Output domains must
      coincide. Inputs take the union. Shared labels merge recursively. -/
  def merge : {d : Nat} → T n L d → T n L d → Option (T n L d)
    | _, .end, .end => some .end
    | _, .var i, .var j => if i = j then some (.var i) else none
    | _, .mu x, .mu y => .mu <$> merge x y
    | _, .branch (dir,p) l s x xs, .branch (dir',q) j t y ys => do
      guard (dir = dir' ∧ p = q)
      let right := Branches.cons j t y ys
      match extract l right with
      | none =>
        guard (dir = .receive)
        return .branch (dir,p) l s x (← mergeRest dir xs right)
      | some (sorts,z,rest) =>
        guard (s = sorts)
        return .branch (dir,p) l s (← merge x z) (← mergeRest dir xs rest)
    | _, _, _ => none

  def mergeRest (dir : Direction) : {d : Nat} → B n L d → B n L d → Option (B n L d)
    | _, .nil, ys => match dir, ys with
      | .receive, _ | .send, .nil => some ys
      | _, _ => none
    | _, .cons l s x xs, ys => do
      match extract l ys with
      | none =>
        guard (dir = .receive)
        return .cons l s x (← mergeRest dir xs ys)
      | some (sorts,z,rest) =>
        guard (s = sorts)
        return .cons l s (← merge x z) (← mergeRest dir xs rest)
end

private theorem missing {l : L} {ys : B n L d} (h : l ∉ ys.labels) : extract l ys = none := by
  cases ys with
  | nil => rfl
  | cons j s y ys =>
    simp [Branches.labels] at h
    simp [extract, h.1, missing (ys := ys) h.2]

private theorem disjointRest (xs ys : B n L d)
    (h : ∀ a ∈ xs.labels, ∀ b ∈ ys.labels, a ≠ b) :
    mergeRest .receive xs ys = some (append xs ys) := by
  cases xs with
  | nil => rfl
  | cons l s x xs =>
    have no : l ∉ ys.labels := fun mem => h _ List.mem_cons_self _ mem rfl
    simp [mergeRest, missing no, append, guard, disjointRest xs ys (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem Apart.join (a : Apart x y) :
    ∃ u, merge x y = some u ∧ ∀ z, Apart x z → Apart y z → Apart u z := by
  cases a with
  | @recv p l s x xs j t y ys ne =>
    let right : B n L d := .cons j t y ys
    have no : l ∉ right.labels := fun mem => ne _ List.mem_cons_self _ mem rfl
    have rest := disjointRest xs right (fun a ha => ne a (List.mem_cons_of_mem _ ha))
    refine ⟨.branch (.receive,p) l s x (append xs right), ?_, ?_⟩
    · unfold right at no rest ⊢
      simp [merge, missing no, rest, guard]
    · intro z first second
      cases first with
      | recv left =>
        cases second with
        | recv rightDisjoint =>
          apply Apart.recv
          rw [append_labels, ← List.cons_append]
          intro a mem
          exact (List.mem_append.mp mem).elim (left a) (rightDisjoint a)


/-- A nonempty right fold. The extra invariant records that an input
    disjoint from every leaf remains disjoint from the result. -/
inductive Fold : {m : Nat} → (Fin (m+1) → T n L d) → T n L d → Prop where
  | one {f : Fin 1 → T n L d} : Fold f (f 0)
  | more {m : Nat} {f : Fin (m+2) → T n L d} {tail out : T n L d} :
      Fold (f ∘ Fin.succ) tail → merge (f 0) tail = some out →
      (∀ z, Apart (f 0) z → Apart tail z → Apart out z) → Fold f out

theorem Fold.apart {f : Fin (m+1) → T n L d} (h : Fold f x)
    (a : ∀ i, Apart (f i) z) : Apart x z := by
  induction h with
  | one => exact a 0
  | more _ _ keep ih => exact keep _ (a 0) (ih fun i => a i.succ)

theorem fold_exists (f : Fin (m+1) → T n L d) (a : ∀ i j, i ≠ j → Apart (f i) (f j)) :
    ∃ out, Fold f out := by
  induction m with
  | zero => exact ⟨_, .one⟩
  | succ m ih =>
    obtain ⟨tail, h⟩ := ih (f ∘ Fin.succ)
      (fun i j ne => a i.succ j.succ (fun eq => ne (Fin.succ_inj.mp eq)))
    have dis := h.apart (z := f 0) fun i => a i.succ 0 (Fin.succ_ne_zero i)
    obtain ⟨out, eq, keep⟩ := dis.symm.join
    exact ⟨out, .more h eq keep⟩

/-- Erase recursion data and merge silent alternatives, preserving
    syntactic recursion binders and the declaration order of labels. -/
inductive Reduces : {k d : Nat} → Local n L k d → T n L d → Prop where
  | stop {k d : Nat} : Reduces (k := k) (d := d) .stop .end
  | call {k d : Nat} {a : Arg k} {i : Fin d} : Reduces (.call i a) (.var i)
  | loop {k d : Nat} {p ty a} {body : Local n L (k+1) (d+1)} {u} :
      Reduces body u → Reduces (.loop p ty a body) (.mu u)
  | act {k d m : Nat} {dir p ls ty} {next : Fin (m+1) → Local n L (k+1) d} {f} :
      (∀ i, Reduces (next i) (f i)) → Reduces (.choice (.act dir p) ls ty next)
        (node (dir,p) ls (fun i => (ty i).base) f)
  | skip {k d m : Nat} {ls ty} {next : Fin (m+1) → Local n L (k+1) d} {f out} :
      (∀ i, Reduces (next i) (f i)) → Fold f out → Reduces (.choice .sum ls ty next) out

omit [DecidableEq L] in
private theorem inputApart {j : Nat} {p : Fin n} {ls : Fin (m+1) → L} {rs : Fin (j+1) → L}
    {s t f g} (a : ∀ i u, ls i ≠ rs u) :
    Apart (node (Direction.receive,p) ls s f : T n L d) (node (.receive,p) rs t g) := by
  apply Apart.recv
  change ∀ i ∈ (menu ls s f).labels, ∀ u ∈ (menu rs t g).labels, i ≠ u
  rw [menu_labels, menu_labels]
  intro i hi u hu
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hu
  exact a v w

theorem reduced_apart {w} {a : Local n L k d} {b : Local n L w d} (h : Compatible a b)
    (left : Reduces a x) (right : Reduces b y) : Apart x y := by
  induction h generalizing x y with
  | recv ne => cases left; cases right; exact inputApart ne
  | left _ ih =>
    cases left with
    | skip all fold => exact fold.apart fun i => ih i (all i) right
  | right _ ih =>
    cases right with
    | skip all fold => exact (fold.apart fun i => (ih i left (all i)).symm).symm

theorem reduces_of_good {a : Local n L k d} (h : Good a) : ∃ x, Reduces a x := by
  induction h with
  | stop => exact ⟨_, .stop⟩
  | call => exact ⟨_, .call⟩
  | loop _ ih =>
    obtain ⟨_, hu⟩ := ih
    exact ⟨_, .loop hu⟩
  | @choice _ _ m c ls ty next _ sil _ ih =>
    let f := fun i => Classical.choose (ih i)
    have ok (i) : Reduces (next i) (f i) := Classical.choose_spec (ih i)
    cases c with
    | act => exact ⟨_, .act ok⟩
    | sum =>
      obtain ⟨_, fold⟩ := fold_exists f fun i j ne => reduced_apart (sil rfl i j ne) (ok i) (ok j)
      exact ⟨_, .skip ok fold⟩

end Basic

end Mpst.Refinement.Recursive
