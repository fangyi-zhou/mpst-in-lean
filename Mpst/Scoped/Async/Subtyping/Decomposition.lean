import Mpst.Scoped.Async.Subtyping.Definition
import Mpst.Scoped.Subtyping.SyncRefutation

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

local notation "BranchTree" => Tree Role Label SortName
local notation "LocalTerm" => Local Role Label SortName 0

namespace Tree

private def numberAlternatives : Nat → List (Alternative Label SortName A) → List (Alternative Label SortName Nat)
  | _, [] => []
  | index, alt :: rest => alt.map (fun _ => index) :: numberAlternatives (index + 1) rest

private def numberHead : Head Role Label SortName A → Head Role Label SortName Nat
  | .end => .end
  | .choice dir peer first rest => .choice dir peer (first.map fun _ => 0) (numberAlternatives 1 rest)

/-- Unfold a total observation function into a history-indexed tree.
Its outgoing alternatives are numbered from zero in menu order. -/
def ofHeads (heads : A → Head Role Label SortName A) (state : A) : BranchTree
  | [] => numberHead (heads state)
  | branch :: history =>
    match (heads state).alternatives[branch]? with
    | some alt => ofHeads heads alt.next history
    | none => .end

theorem child_ofHeads {heads : A → Head Role Label SortName A} {state : A} {branch : Nat}
    {alt : Alternative Label SortName A} (selected : (heads state).alternatives[branch]? = some alt) :
    (ofHeads heads state).child branch = ofHeads heads alt.next := by
  funext history
  simp [child, ofHeads, selected]

private theorem numberedMenu {related : A → B → Prop} (children : Nat → B)
    (alternatives : List (Alternative Label SortName A)) (start : Nat)
    (continuations : ∀ i alt, alternatives[i]? = some alt → related alt.next (children (start + i))) :
    Pruning.Menu related alternatives ((numberAlternatives start alternatives).map (Alternative.map children)) := by
  induction alternatives generalizing start with
  | nil => exact .nil
  | cons alt rest ih =>
    rcases alt with ⟨label, sorts, next⟩
    have first := continuations 0 ⟨label, sorts, next⟩ rfl
    apply Pruning.Menu.cons rfl rfl first
    apply ih
    intro i alt present
    rw [Nat.add_right_comm start 1 i]
    exact continuations (i + 1) alt present

private theorem ofHeads_menu {heads : A → Head Role Label SortName A} {state : A}
    {related : A → BranchTree → Prop}
    (continuations : ∀ alt ∈ (heads state).alternatives, related alt.next (ofHeads heads alt.next)) :
    Pruning.Menu related (heads state).alternatives (ofHeads heads state).head.alternatives := by
  change Pruning.Menu related (heads state).alternatives
    ((numberHead (heads state)).map (ofHeads heads state).child).alternatives
  cases visible : heads state with
  | «end» => exact .nil
  | choice direction peer first rest =>
    change Pruning.Menu related (first :: rest)
      (((first.map fun _ => 0).map (ofHeads heads state).child) ::
        (numberAlternatives 1 rest).map (Alternative.map (ofHeads heads state).child))
    rcases first with ⟨label, sorts, next⟩
    refine .cons rfl rfl ?_ (numberedMenu _ _ _ ?_)
    · have there : (heads state).alternatives[0]? = some ⟨label, sorts, next⟩ := by rw [visible]; rfl
      change related next ((ofHeads heads state).child 0)
      rw [child_ofHeads there]
      apply continuations ⟨label, sorts, next⟩
      rw [visible]
      exact List.mem_cons_self
    · intro i alt present
      have there : (heads state).alternatives[1 + i]? = some alt := by
        rw [visible, Nat.add_comm 1 i]
        exact present
      rw [child_ofHeads there]
      apply continuations
      rw [visible]
      exact List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨i, present⟩)

private theorem numberAlternatives_map (f : A → B) (index : Nat)
    (choices : List (Alternative Label SortName A)) :
    numberAlternatives index (choices.map (Alternative.map f)) = numberAlternatives index choices := by
  induction choices generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases first
    simp [numberAlternatives, Alternative.map, ih]

private theorem numberHead_map (f : A → B) (head : Head Role Label SortName A) :
    numberHead (head.map f) = numberHead head := by
  cases head with
  | «end» => rfl
  | choice _ _ first rest =>
    cases first
    simp [Head.map, Alternative.map, numberHead, numberAlternatives_map]

/-- Form a tree from one head whose alternatives already contain unfolded children. -/
def graft (head : Head Role Label SortName BranchTree) : BranchTree
  | [] => numberHead head
  | index :: history =>
    match head.alternatives[index]? with
    | some alt => alt.next history
    | none => .end

/-- Grafting indexes the root alternatives independently of the children. -/
theorem graft_root_map (head : Head Role Label SortName A) (first last : A → BranchTree) :
    graft (head.map first) [] = graft (head.map last) [] := by
  simp only [graft, numberHead_map]

private theorem Menu.eq {choices retained : List (Alternative Label SortName A)}
    (same : Pruning.Menu Eq choices retained) : choices = retained := by
  induction same with
  | nil => rfl
  | cons label sorts next _ ih => cases label; cases sorts; cases next; cases ih; rfl

private theorem child_graft {head : Head Role Label SortName BranchTree}
    {index : Nat} {alt : Alternative Label SortName BranchTree}
    (lookup : head.alternatives[index]? = some alt) : (graft head).child index = alt.next := by
  funext history
  simp [graft, child, lookup]

@[simp] theorem head_graft (head : Head Role Label SortName BranchTree) : (graft head).head = head := by
  change (numberHead head).map (graft head).child = head
  cases head with
  | «end» => rfl
  | choice dir peer first rest =>
    let root : Head Role Label SortName BranchTree := Head.choice dir peer first rest
    have firstChild : (graft root).child 0 = first.next := child_graft (head := root) rfl
    have restChildren : (rest : List (Alternative Label SortName BranchTree)) =
        (numberAlternatives 1 rest).map (Alternative.map (graft root).child) := by
      apply Menu.eq (numberedMenu _ _ _ ?_)
      intro index alt lookup
      have successor : root.alternatives[1 + index]? = some alt := by
        rw [Nat.add_comm]
        exact lookup
      exact (child_graft successor).symm
    change Head.choice dir peer ((first.map (fun _ => 0)).map (graft root).child)
      ((numberAlternatives 1 rest).map (Alternative.map (graft root).child)) = Head.choice dir peer first rest
    rw [← restChildren]
    cases first
    simp [Alternative.map, firstChild]


/-- Unfolding the successors separately gives the same tree as unfolding the entire graph. -/
theorem ofHeads_eq_graft (heads : A → Head Role Label SortName A) (state : A) :
    ofHeads heads state = graft ((heads state).map (ofHeads heads)) := by
  funext history
  cases history with
  | nil => simp [ofHeads, graft, numberHead_map]
  | cons index rest =>
    simp only [ofHeads, graft, Head.alternatives_map, List.getElem?_map]
    cases (heads state).alternatives[index]? <;> rfl

/-- An unfolding exposes the coalgebra head with unfolded continuations. -/
theorem head_ofHeads (heads : A → Head Role Label SortName A) (state : A) :
    (ofHeads heads state).head = (heads state).map (ofHeads heads) := by
  conv => lhs; rw [ofHeads_eq_graft, head_graft]

/-- An embedding that preserves heads preserves the unfolding at every embedded state. -/
theorem ofHeads_embed (left : A → Head Role Label SortName A) (right : B → Head Role Label SortName B)
    (embed : A → B) (preserves : ∀ a, right (embed a) = (left a).map embed) (state : A) :
    ofHeads right (embed state) = ofHeads left state := by
  funext history
  induction history generalizing state with
  | nil => simp [ofHeads, preserves, numberHead_map]
  | cons index rest ih =>
    simp only [ofHeads, preserves, Head.alternatives_map, List.getElem?_map]
    cases (left state).alternatives[index]? with
    | none => rfl
    | some alt => exact ih alt.next

end Tree

private def restrictFirst (resolve : Direction) (head : Head Role Label SortName A) : Head Role Label SortName A :=
  match head with
  | .end => .end
  | .choice direction peer first rest =>
    .choice direction peer first (if direction = resolve then [] else rest)

private theorem continuation_of_restrictFirst (resolve : Direction) {head : Head Role Label SortName A}
    {alt : Alternative Label SortName A} (present : alt ∈ (restrictFirst resolve head).alternatives) :
    alt ∈ head.alternatives := by
  cases head with
  | «end» => exact present
  | choice direction peer first rest =>
    by_cases chosen : direction = resolve
    · simp only [restrictFirst, chosen, ↓reduceIte, Head.alternatives, List.mem_singleton] at present
      exact List.mem_cons.mpr (.inl present)
    · simpa [restrictFirst, chosen] using present

/-- Every total observation admits a pruning in either direction.
Choosing the first matching alternative gives one witness. -/
theorem Prunes.exists_of_progress {observe : Observe Role Label SortName A}
    {invariant : A → Prop}
    (progress : ∀ state, invariant state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    (resolve : Direction) {state : A} (valid : invariant state) :
    ∃ tree, Prunes resolve observe state tree := by
  classical
  let source (state : A) := if existsProof : invariant state then (progress state existsProof).choose else .end
  let heads (state : A) := restrictFirst resolve (source state)
  let unfoldTree := Tree.ofHeads heads
  let related := fun a tree => invariant a ∧ tree = unfoldTree a
  refine ⟨unfoldTree state, Prunes.coinduct resolve observe related ?_ state _ ⟨valid, rfl⟩⟩
  rintro current _ ⟨active, rfl⟩
  have sourceHead : observe current (source current) ∧
      ∀ alt ∈ (source current).alternatives, invariant alt.next := by
    simpa [source, active] using (progress current active).choose_spec
  have pruned := Tree.ofHeads_menu (state := current) (heads := heads) (related := related)
    (fun alt present => ⟨sourceHead.2 alt (continuation_of_restrictFirst resolve present), rfl⟩)
  refine ⟨source current, sourceHead.1, ?_⟩
  change Pruning.Menu related (restrictFirst resolve (source current)).alternatives
    (unfoldTree current).head.alternatives at pruned
  generalize observed : source current = visible at pruned ⊢
  have root : (unfoldTree current).head = (Tree.numberHead (restrictFirst resolve visible)).map (unfoldTree current).child := by
    change (Tree.numberHead (restrictFirst resolve (source current))).map _ = _
    rw [observed]
  cases visible with
  | «end» => rw [root]; exact .end
  | choice direction peer first rest =>
    by_cases selected : direction = resolve
    · subst direction
      have headShape : (unfoldTree current).head =
          .choice resolve peer (first.map fun _ => (unfoldTree current).child 0) [] := by
        rw [root]
        simp [restrictFirst, Tree.numberHead, Tree.numberAlternatives, Head.map, Alternative.map]
      rw [headShape]
      rw [headShape] at pruned
      apply Pruning.Rule.select
      intro alt member
      have inPruned := pruned.backward alt member
      obtain ⟨original, present, label, payload, next⟩ := inPruned
      exact ⟨original, continuation_of_restrictFirst resolve present, label, payload, next⟩
    · have headShape : (unfoldTree current).head =
          .choice direction peer (first.map fun _ => (unfoldTree current).child 0)
            ((Tree.numberAlternatives 1 rest).map (Alternative.map (unfoldTree current).child)) := by
        rw [root]
        simp [restrictFirst, selected, Tree.numberHead, Head.map, Alternative.map]
      rw [headShape]
      rw [headShape] at pruned
      exact .retain selected (by simpa [restrictFirst, selected, Head.alternatives] using pruned)

/-- Both kinds of decompositions exist for validated recursive endpoints. -/
theorem exists_decomposition [DecidableEq Label] {type : LocalTerm}
    (guarded : type.guarded) (distinct : type.distinctLabels) (resolve : Direction) :
    ∃ tree, Prunes resolve observes type tree := by
  obtain ⟨_, valid, progress⟩ := validated_observations guarded distinct
  exact Prunes.exists_of_progress (fun current active => by
    obtain ⟨head, observed, _, next⟩ := progress current active
    exact ⟨head, observed, next⟩) resolve valid

end Mpst.Scoped.Local.Async
