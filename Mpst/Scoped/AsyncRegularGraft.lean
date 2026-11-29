import Mpst.Scoped.AsyncDecomposition
import Mpst.Scoped.RegularLocal

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A : Type}

local notation "BranchTree" => Tree Role Label SortName
local notation "TypeGraph" => Graph Role Label SortName

/-- The tree unfolds from a state of a finite graph with unique menu labels. -/
def Tree.HasRegularPresentation (tree : BranchTree) : Prop :=
  ∃ (graph : TypeGraph) (state : graph.State), graph.WellFormed ∧ tree = Tree.ofHeads graph.head state

private def indexedHead (head : Head Role Label SortName A) :
    Head Role Label SortName (Fin head.alternatives.length) :=
  match head with
  | .end => .end
  | .choice dir peer first rest =>
    .choice dir peer (first.map fun _ => ⟨0, Nat.zero_lt_succ _⟩)
      (List.ofFn fun i : Fin rest.length => (rest[i.val]).map (fun _ => i.succ))

private theorem indexedHead_map (head : Head Role Label SortName A) :
    (indexedHead head).map (fun i => head.alternatives[i.val].next) = head := by
  cases head with
  | «end» => rfl
  | choice dir peer first rest =>
    cases first
    simp only [indexedHead, Head.map, List.map_ofFn]
    congr 1
    conv => rhs; rw [← List.ofFn_getElem (xs := rest)]
    apply congrArg (List.ofFn (n := rest.length))
    funext i
    simp [Alternative.map, Head.alternatives, Fin.val_succ]

private def graftGraph {count : Nat} (head : Head Role Label SortName (Fin count))
    (children : Fin count → TypeGraph) : TypeGraph := by
  let State := Unit ⊕ (Σ i, (children i).State)
  let embed (i : Fin count) (state : (children i).State) : State := .inr ⟨i, state⟩
  let states : List State :=
    .inl () :: (List.finRange count).flatMap fun i => (children i).states.map (embed i)
  letI (i : Fin count) : DecidableEq (children i).State := (children i).stateEq
  refine ⟨State, states, ?_, inferInstance, .inl (), fun
    | .inl _ => head.map (fun i => embed i (children i).start)
    | .inr ⟨i, state⟩ => ((children i).head state).map (embed i)⟩
  rintro (⟨⟩ | ⟨i, state⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i, by simp, List.mem_map_of_mem ((children i).allStates state)⟩)

private theorem graftGraph_form {count : Nat} (head : Head Role Label SortName (Fin count))
    (children : Fin count → TypeGraph) (root : (head.alternatives.map Alternative.label).Nodup)
    (form : ∀ i, (children i).WellFormed) :
    (graftGraph head children).WellFormed := by
  rintro (⟨⟩ | ⟨i, state⟩)
  · change ((head.map _).alternatives.map Alternative.label).Nodup
    exact (Head.map_labels _ _).symm ▸ root
  · change ((((children i).head state).map _).alternatives.map Alternative.label).Nodup
    exact (Head.map_labels _ _).symm ▸ form i state

private theorem graftGraph_unfold {count : Nat} (head : Head Role Label SortName (Fin count))
    (children : Fin count → TypeGraph) :
    Tree.ofHeads (graftGraph head children).head (graftGraph head children).start =
      Tree.graft (head.map (fun i => Tree.ofHeads (children i).head (children i).start)) := by
  let graph := graftGraph head children
  let embed (i : Fin count) : graph.State := .inr ⟨i, (children i).start⟩
  have child (i : Fin count) :
      Tree.ofHeads graph.head (embed i) =
        Tree.ofHeads (children i).head (children i).start :=
    Tree.ofHeads_embed (children i).head graph.head (fun state => .inr ⟨i, state⟩)
      (fun _ => rfl) (children i).start
  conv => lhs; rw [Tree.ofHeads_eq_graft]
  congr 1
  change (head.map embed).map (Tree.ofHeads graph.head) = _
  cases head with
  | «end» => rfl
  | choice dir peer first rest =>
    simp only [Head.map]
    congr 1
    · cases first
      simp only [Alternative.map, child]
    · rw [List.map_map]
      apply congrArg (fun f => rest.map f)
      funext alt
      cases alt
      simp only [Function.comp_apply, Alternative.map, child]

/-- A head with finitely many regular continuations has a regular presentation. -/
theorem Tree.hasRegularPresentation_graft (head : Head Role Label SortName BranchTree)
    (unique : (head.alternatives.map Alternative.label).Nodup)
    (regular : ∀ alt ∈ head.alternatives, alt.next.HasRegularPresentation) :
    (Tree.graft head).HasRegularPresentation := by
  classical
  let target (i : Fin head.alternatives.length) := head.alternatives[i.val].next
  have presentations (i : Fin head.alternatives.length) : (target i).HasRegularPresentation :=
    regular _ (List.getElem_mem _)
  let children (i : Fin head.alternatives.length) := (presentations i).choose
  let states (i : Fin head.alternatives.length) : (children i).State :=
    (presentations i).choose_spec.choose
  have details (i : Fin head.alternatives.length) :
      (children i).WellFormed ∧ target i = Tree.ofHeads (children i).head (states i) :=
    (presentations i).choose_spec.choose_spec
  let rooted (i : Fin head.alternatives.length) : TypeGraph :=
    { children i with start := states i }
  let graph := graftGraph (indexedHead head) rooted
  have labels : ((indexedHead head).alternatives.map Alternative.label).Nodup := by
    rw [← Head.map_labels (indexedHead head) target, indexedHead_map]
    exact unique
  refine ⟨graph, graph.start, graftGraph_form _ _ labels (fun i => (details i).1), ?_⟩
  rw [graftGraph_unfold]
  have equality (i : Fin head.alternatives.length) :
      Tree.ofHeads (rooted i).head (rooted i).start = target i := (details i).2.symm
  simp only [equality]
  exact congrArg Tree.graft (indexedHead_map head).symm

end Mpst.Scoped.Local.Async
