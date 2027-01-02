import Mpst.Scoped.Async.Subtyping.RegularDecomposition
import Mpst.Scoped.Subtyping.SyncRefutation

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "L" => Local Role Label SortName 0
local notation "T" => Tree Role Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "BranchesOf" => Branches (Direction × Role) Label SortName 0

private def headAllowed {State : Type} (allowed : Direction × Role → Prop) : Head Role Label SortName State → Prop
  | .end => True
  | .choice direction peer _ _ => allowed (direction, peer)

private def FiniteThrough (allowed : Direction × Role → Prop) : Nat → T → Prop
  | 0, _ => False
  | depth + 1, tree =>
    headAllowed allowed tree.head ∧ (tree.head.alternatives.map Alternative.label).Nodup ∧
      ∀ alt ∈ tree.head.alternatives, FiniteThrough allowed depth alt.next

private def quoteBranches (resume : T → L) (alternatives : List Alt) : BranchesOf :=
  alternatives.foldr (fun alt rest => .cons alt.label alt.sorts (resume alt.next) rest) .nil

private def quote : Nat → T → L
  | 0, _ => .end
  | depth + 1, tree =>
    match tree.head with
    | .end => .end
    | .choice direction peer first rest =>
      .branch (direction, peer) first.label first.sorts (quote depth first.next) (quoteBranches (quote depth) rest)

private theorem quoteBranches_alternatives (resume : T → L) (alternatives : List Alt) :
    (quoteBranches resume alternatives).alternatives = alternatives.map (Alternative.map resume) := by
  induction alternatives with
  | nil => rfl
  | cons alt rest ih =>
    simp only [quoteBranches, List.foldr_cons, Branches.alternatives, List.map_cons] at ih ⊢
    exact congrArg (List.cons (alt.map resume)) ih

private theorem quote_observes {tree : T} (depth : Nat) :
    observes (quote (depth + 1) tree) (tree.head.map (quote depth)) := by
  rw [quote]
  cases visible : tree.head with
  | «end» => exact ⟨.end, .end, rfl⟩
  | choice direction peer first rest =>
    refine ⟨_, .branch, ?_⟩
    simp only [headView, Head.map, quoteBranches_alternatives, Alternative.map]

private theorem quote_bisimilar {allowed : Direction × Role → Prop} {tree : T} {depth : Nat}
    (finite : FiniteThrough allowed depth tree) :
    Bisimilar Tree.observes observes tree (quote depth tree) := by
  let represents (tree : T) (type : L) :=
    ∃ depth, FiniteThrough allowed depth tree ∧ type = quote depth tree
  refine ⟨represents, ⟨depth, finite, rfl⟩, ?_⟩
  rintro tree _ ⟨depth, valid, rfl⟩
  cases depth with
  | zero => exact valid.elim
  | succ depth =>
    let matched (first second : T) := FiniteThrough allowed depth first ∧ first = second
    have heads : Head.Half matched tree.head tree.head :=
      Head.Half.refl (fun alt member => ⟨valid.2.2 alt member, rfl⟩)
    refine ⟨tree.head, tree.head.map (quote depth), rfl, quote_observes depth, ?_, ?_⟩
    · exact heads.map_right (quote depth) (fun ⟨next, same⟩ => ⟨depth, next, congrArg (quote depth) same.symm⟩)
    · exact heads.map_left (quote depth) (fun ⟨next, same⟩ => ⟨depth, same ▸ next, congrArg (quote depth) same⟩)

private theorem quoteBranches_valid [DecidableEq Label] {allowed : Direction × Role → Prop}
    (resume : T → L) (alternatives : List Alt)
    (valid : ∀ alt ∈ alternatives, (resume alt.next).recursionFree ∧
      (resume alt.next).distinctLabels ∧ (resume alt.next).AllGuards allowed) :
    (quoteBranches resume alternatives).recursionFree ∧
      (quoteBranches resume alternatives).distinctAlternatives ∧ (quoteBranches resume alternatives).AllGuards allowed := by
  induction alternatives with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons alt rest ih =>
    obtain ⟨finite, unique, permitted⟩ := valid alt List.mem_cons_self
    obtain ⟨finiteRest, uniqueRest, permittedRest⟩ :=
      ih (fun other member => valid other (List.mem_cons_of_mem _ member))
    exact ⟨Bool.and_eq_true_iff.mpr ⟨finite, finiteRest⟩,
      Bool.and_eq_true_iff.mpr ⟨unique, uniqueRest⟩, permitted, permittedRest⟩

private theorem quote_valid [DecidableEq Label] {allowed : Direction × Role → Prop}
    {tree : T} {depth : Nat} (valid : FiniteThrough allowed depth tree) :
    (quote depth tree).recursionFree ∧ (quote depth tree).distinctLabels ∧ (quote depth tree).AllGuards allowed := by
  induction depth generalizing tree with
  | zero => exact valid.elim
  | succ depth ih =>
    change headAllowed allowed tree.head ∧ (tree.head.alternatives.map Alternative.label).Nodup ∧
      (∀ alt ∈ tree.head.alternatives, FiniteThrough allowed depth alt.next) at valid
    rw [quote]
    cases visible : tree.head with
    | «end» => exact ⟨rfl, rfl, trivial⟩
    | choice direction peer first rest =>
      rw [visible] at valid
      obtain ⟨headGuard, labels, children⟩ := valid
      obtain ⟨finite, unique, permitted⟩ := ih (children first List.mem_cons_self)
      obtain ⟨finiteRest, uniqueRest, permittedRest⟩ := quoteBranches_valid (quote depth) rest
        (fun alt member => ih (children alt (List.mem_cons_of_mem _ member)))
      have restLabels : (quoteBranches (quote depth) rest).labels = rest.map Alternative.label := by
        rw [← Branches.alternatives_labels, quoteBranches_alternatives]
        simp [List.map_map, Function.comp_def, Alternative.map]
      refine ⟨Bool.and_eq_true_iff.mpr ⟨finite, finiteRest⟩, ?_, headGuard, permitted, permittedRest⟩
      simpa [Term.distinctLabels, restLabels, unique, uniqueRest, Head.alternatives] using labels

private theorem menu_labels {related : L → T → Prop}
    {left : List (Alternative Label SortName L)} {right : List Alt}
    (menu : Pruning.Menu related left right) : left.map Alternative.label = right.map Alternative.label := by
  induction menu with
  | nil => rfl
  | cons label _ _ _ ih => simp [label, ih]

private theorem pruned_head_valid {allowed : Direction × Role → Prop} {resolve : Direction} {related : L → T → Prop}
    {before : Head Role Label SortName L} {after : Head Role Label SortName T}
    (pruning : Pruning.Rule resolve related before after)
    (permitted : headAllowed allowed before)
    (unique : (before.alternatives.map Alternative.label).Nodup) :
    headAllowed allowed after ∧ (after.alternatives.map Alternative.label).Nodup := by
  cases pruning with
  | «end» => exact ⟨trivial, List.nodup_nil⟩
  | select _ => exact ⟨permitted, by simp [Head.alternatives]⟩
  | retain _ menu =>
    refine ⟨permitted, ?_⟩
    simp only [Head.alternatives] at unique ⊢
    rw [← menu_labels menu]
    exact unique

private theorem finiteThrough_of_prunes [SizeOf Role] {allowed : Direction × Role → Prop} {resolve : Direction}
    {source : L} {tree : T} {depth : Nat} (bound : sizeOf source < depth)
    (finite : source.recursionFree) (unique : Unambiguous source) (valid : source.AllGuards allowed)
    (pruned : Prunes resolve observes source tree) : FiniteThrough allowed depth tree := by
  induction depth generalizing source tree with
  | zero => omega
  | succ depth ih =>
    obtain ⟨head, observed, rule⟩ := pruned.heads
    have allowedHead : headAllowed allowed head := by
      cases head with
      | «end» => trivial
      | choice direction peer first rest =>
        have moves : ObservedStep observes direction peer first.label first.sorts source first.next :=
          ⟨_, observed, .choose (by cases first; exact List.mem_cons_self)⟩
        exact ((observes_step_iff.mp moves).allGuards valid).1
    obtain ⟨permitted, labels⟩ := pruned_head_valid rule allowedHead ((Unambiguous.eq_1 source ▸ unique).1 _ observed)
    refine ⟨permitted, labels, ?_⟩
    intro alt member
    have moved : ∃ direction peer, ObservedStep Tree.observes direction peer alt.label alt.sorts tree alt.next := by
      cases visible : tree.head with
      | «end» => simp [visible, Head.alternatives] at member
      | choice direction peer first rest =>
        rw [visible] at member
        exact ⟨direction, peer, _, visible, .choose (by cases alt; exact member)⟩
    obtain ⟨_, _, move⟩ := moved
    obtain ⟨_, original, continues⟩ := pruned.back_step move
    have moves := observes_step_iff.mp original
    obtain ⟨finiteNext, small⟩ := moves.finite_continuation finite
    exact ih (by omega) finiteNext (unique.step moves) (moves.allGuards valid).2 continues

/-- A pruning of a recursion-free endpoint has a recursion-free scoped
representation preserving every branch and all guard and label invariants. -/
theorem Prunes.exists_finite_representation [SizeOf Role] [DecidableEq Label]
    {allowed : Direction × Role → Prop} {resolve : Direction} {source : L} {tree : T}
    (pruned : Prunes resolve observes source tree)
    (finite : source.recursionFree) (unique : source.distinctLabels) (valid : source.AllGuards allowed) :
    ∃ represented : L, represented.recursionFree ∧ represented.guarded ∧ represented.distinctLabels ∧
      represented.AllGuards allowed ∧ Bisimilar Tree.observes observes tree represented := by
  have good := finiteThrough_of_prunes (Nat.lt_succ_self (sizeOf source)) finite
    (Unambiguous.of_validated (Term.recursionFree_guarded finite) unique) valid pruned
  obtain ⟨recursionFree, labels, guards⟩ := quote_valid good
  exact ⟨_, recursionFree, Term.recursionFree_guarded recursionFree, labels, guards, quote_bisimilar good⟩

end Mpst.Scoped.Local.Async
