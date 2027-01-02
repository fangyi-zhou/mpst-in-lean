import Mpst.Scoped.Async.Pruning.Avoiding

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B C : Type}

local notation "T" => Tree Role Label SortName
local notation "Alt[" A "]" => Alternative Label SortName A

/-- Cut a tree at the requested depth, retaining ordered menus and using
canonical branch indices. -/
def Tree.truncate : Nat → T → T
  | 0, _ => graft .end
  | depth + 1, tree => graft (tree.head.map (truncate depth))

private theorem Pruning.Menu.map_eq_iff {left : List (Alt[A])} {right : List (Alt[B])}
    (first : A → C) (last : B → C) :
    left.map (Alternative.map first) = right.map (Alternative.map last) ↔
      Pruning.Menu (fun a b => first a = last b) left right := by
  constructor
  · intro same
    induction left generalizing right with
    | nil =>
      cases right with
      | nil => exact .nil
      | cons => cases same
    | cons left rest ih =>
      cases right with
      | nil => cases same
      | cons right more =>
        obtain ⟨label, sorts, next⟩ := left
        obtain ⟨otherLabel, otherSorts, otherNext⟩ := right
        simp only [List.map_cons, Alternative.map, List.cons.injEq, Alternative.mk.injEq] at same
        exact .cons same.1.1 same.1.2.1 same.1.2.2 (ih same.2)
  · intro menu
    induction menu with
    | nil => rfl
    | cons label sorts next _ ih =>
      simp only [List.map_cons, Alternative.map, label, sorts, next, ih]

theorem Tree.truncate_eq_iff {depth : Nat} {first last : T} :
    first.truncate depth = last.truncate depth ↔ first.AgreesThrough depth last := by
  induction depth generalizing first last with
  | zero => simp [Tree.truncate, Tree.AgreesThrough, Tree.MatchesThrough]
  | succ depth ih =>
    have byHead : first.truncate (depth + 1) = last.truncate (depth + 1) ↔
        first.head.map (Tree.truncate depth) = last.head.map (Tree.truncate depth) := by
      exact ⟨fun same => by simpa only [Tree.truncate, Tree.head_graft] using congrArg Tree.head same,
        congrArg Tree.graft⟩
    rw [byHead]
    cases before : first.head <;> cases after : last.head <;>
      simp only [Tree.AgreesThrough, Tree.MatchesThrough, before, after, Head.map,
        Head.choice.injEq, reduceCtorEq]
    constructor
    · rintro ⟨rfl, rfl, firstSame, restSame⟩
      refine ⟨rfl, rfl, Pruning.Menu.mono
        (related := fun a b => a.truncate depth = b.truncate depth) ?_ (fun same => ih.mp same)⟩
      apply (Pruning.Menu.map_eq_iff (Tree.truncate depth) (Tree.truncate depth)).mp
      simp only [List.map_cons, firstSame, restSame]
    · rintro ⟨rfl, rfl, paired⟩
      have menus := (Pruning.Menu.map_eq_iff (Tree.truncate depth) (Tree.truncate depth)).mpr
        (paired.mono (fun same => ih.mpr same))
      exact ⟨rfl, rfl, List.cons.inj menus⟩

theorem Tree.truncate_truncate {small large : Nat} (inside : small ≤ large) (tree : T) :
    (tree.truncate large).truncate small = tree.truncate small := by
  induction small generalizing large tree with
  | zero => rfl
  | succ small ih =>
    cases large with
    | zero => omega
    | succ large =>
      simp only [Tree.truncate, Tree.head_graft]
      apply congrArg Tree.graft
      have child (state : T) : (state.truncate large).truncate small = state.truncate small :=
        ih (Nat.le_of_succ_le_succ inside) state
      cases tree.head <;> simp [Head.map, Alternative.map, List.map_map, Function.comp_def, child]

theorem Tree.AgreesThrough.lower {small large : Nat} {first last : T}
    (agrees : first.AgreesThrough large last) (inside : small ≤ large) :
    first.AgreesThrough small last := by
  apply Tree.truncate_eq_iff.mp
  rw [← Tree.truncate_truncate inside first, ← Tree.truncate_truncate inside last, Tree.truncate_eq_iff.mpr agrees]

private theorem Tree.truncate_lookup {small large : Nat} {history : List Nat}
    (inside : history.length < small) (enough : small ≤ large) (tree : T) :
    tree.truncate small history = tree.truncate large history := by
  induction history generalizing tree small large with
  | nil =>
    cases small with
    | zero => simp at inside
    | succ small =>
      cases large with
      | zero => omega
      | succ large => exact Tree.graft_root_map _ _ _
  | cons branch history ih =>
    cases small with
    | zero => simp at inside
    | succ small =>
      cases large with
      | zero => omega
      | succ large =>
        simp only [Tree.truncate, Tree.graft, Head.alternatives_map, List.getElem?_map]
        cases found : tree.head.alternatives[branch]? with
        | none => rfl
        | some alt => exact ih (Nat.lt_of_succ_lt_succ inside) (Nat.le_of_succ_le_succ enough) alt.next

private theorem Pruning.Menu.map_both {related : B → C → Prop} (first : A → B) (last : A → C)
    (alternatives : List (Alt[A])) (children : ∀ alt ∈ alternatives, related (first alt.next) (last alt.next)) :
    Pruning.Menu related (alternatives.map (Alternative.map first)) (alternatives.map (Alternative.map last)) := by
  induction alternatives with
  | nil => exact .nil
  | cons first rest ih =>
    cases first
    exact .cons rfl rfl (children _ List.mem_cons_self)
      (ih fun alt member => children alt (List.mem_cons_of_mem _ member))

private theorem Tree.agreesThrough_of_lookup_eq {depth : Nat} {first last : T}
    (agrees : ∀ history : List Nat, history.length < depth → first history = last history) :
    first.AgreesThrough depth last := by
  induction depth generalizing first last with
  | zero => trivial
  | succ depth ih =>
    have root := agrees [] (by simp)
    change first [] = last [] at root
    cases head : first [] with
    | «end» =>
      simp only [Tree.AgreesThrough, Tree.MatchesThrough, Tree.head, ← root, head, Head.map]
    | choice direction peer a rest =>
      simp only [Tree.AgreesThrough, Tree.MatchesThrough, Tree.head, ← root, head, Head.map]
      refine ⟨trivial, trivial, Pruning.Menu.map_both first.child last.child (a :: rest) (fun alt _ => ?_)⟩
      exact ih (fun history short => agrees (alt.next :: history) (Nat.succ_lt_succ short))

/-- Reconstruct a tree from a coherent sequence of finite prefixes. -/
theorem Tree.exists_of_coherent_truncations (approximants : Nat → T)
    (coherent : ∀ {i j}, i ≤ j → (approximants i).truncate i = (approximants j).truncate i) :
    ∃ limit : T, ∀ depth, limit.AgreesThrough depth (approximants depth) := by
  let limit : T := fun history =>
    (approximants (history.length + 1)).truncate (history.length + 1) history
  refine ⟨limit, fun depth => Tree.truncate_eq_iff.mp ?_⟩
  have raw : limit.AgreesThrough depth ((approximants depth).truncate depth) := by
    apply Tree.agreesThrough_of_lookup_eq
    intro history short
    have inside : history.length + 1 ≤ depth := short
    change (approximants (history.length + 1)).truncate (history.length + 1) history = _
    rw [coherent inside]
    exact Tree.truncate_lookup (Nat.lt_succ_self _) inside _
  rw [Tree.truncate_eq_iff.mpr raw, Tree.truncate_truncate (Nat.le_refl depth)]

private def menuOptions (options : Alt[A] → List T) : List (Alt[A]) → List (List (Alt[T]))
  | [] => [[]]
  | first :: rest =>
    (options first).flatMap fun child =>
      (menuOptions options rest).map fun tail => first.map (fun _ => child) :: tail

private theorem Pruning.Menu.truncation_mem_options {observe : Observe Role Label SortName A}
    {resolve : Direction} {source : List (Alt[A])} {target : List (Alt[T])} {depth : Nat}
    (paired : Pruning.Menu (Prunes resolve observe) source target)
    (options : Alt[A] → List T)
    (covered : ∀ alt ∈ source, ∀ child, Prunes resolve observe alt.next child → child.truncate depth ∈ options alt) :
    target.map (Alternative.map (Tree.truncate depth)) ∈ menuOptions options source := by
  induction paired with
  | nil => exact List.mem_cons_self
  | @cons label nextLabel sorts nextSorts sourceChild targetChild left right sameLabel sameSorts next _ ih =>
    cases sameLabel
    cases sameSorts
    refine List.mem_flatMap.mpr ⟨_, covered _ List.mem_cons_self _ next, ?_⟩
    exact List.mem_map_of_mem (ih (fun alt member => covered alt (List.mem_cons_of_mem _ member)))

/-- At each finite depth the prunings from a fixed observation have
only finitely many distinct prefixes. -/
theorem Prunes.finitely_many_truncations {observe : Observe Role Label SortName A}
    (functional : observe.Functional) (resolve : Direction) (depth : Nat) (source : A) :
    ∃ options : List T, ∀ tree, Prunes resolve observe source tree → tree.truncate depth ∈ options := by
  classical
  induction depth generalizing source with
  | zero => exact ⟨[Tree.graft .end], fun _ _ => List.mem_cons_self⟩
  | succ depth ih =>
    by_cases present : ∃ head, observe source head
    · obtain ⟨head, seen⟩ := present
      let options (alt : Alt[A]) := (ih alt.next).choose
      have covered (alt : Alt[A]) (child : T) (pruned : Prunes resolve observe alt.next child) :
          child.truncate depth ∈ options alt := (ih alt.next).choose_spec child pruned
      cases head with
      | «end» =>
        refine ⟨[Tree.graft .end], fun tree pruned => ?_⟩
        obtain ⟨_, shown, rule⟩ := pruned.heads
        obtain rfl := functional shown seen
        generalize root : tree.head = head at rule
        cases rule
        simp [Tree.truncate, root, Head.map]
      | choice direction peer first rest =>
        let menu := first :: rest
        let single (alt : Alt[A]) := (options alt).map fun child =>
          Tree.graft (.choice direction peer (alt.map fun _ => child) [])
        let selected := menu.flatMap single
        let asTree : List (Alt[T]) → T
          | [] => Tree.graft .end
          | first :: rest => Tree.graft (.choice direction peer first rest)
        let retained := (menuOptions options menu).map asTree
        refine ⟨selected ++ retained, fun tree pruned => ?_⟩
        obtain ⟨_, shown, rule⟩ := pruned.heads
        obtain rfl := functional shown seen
        generalize root : tree.head = head at rule
        cases rule with
        | select includes =>
          obtain ⟨alt, offered, sameLabel, sameSorts, continues⟩ := includes _ List.mem_cons_self
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨alt, offered, List.mem_map.mpr
            ⟨_, covered alt _ continues, by
              rw [Tree.truncate, root]
              simp only [Head.map, List.map_nil, Alternative.map]
              cases alt
              cases sameLabel
              cases sameSorts
              rfl⟩⟩)
        | retain _ paired =>
          apply List.mem_append_right selected
          refine List.mem_map.mpr ⟨_, paired.truncation_mem_options options (fun alt _ => covered alt), ?_⟩
          rw [Tree.truncate, root]
          rfl
    · refine ⟨[], fun tree pruned => ?_⟩
      obtain ⟨head, seen, _⟩ := pruned.heads
      exact (present ⟨head, seen⟩).elim

end Mpst.Scoped.Local.Async
