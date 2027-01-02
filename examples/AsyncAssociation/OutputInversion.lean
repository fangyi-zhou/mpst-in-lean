import Mpst.Scoped.Async.Association.Context.Output
import Mpst.Scoped.Async.Subtyping.RegularDecomposition

namespace Mpst.Examples.AsyncAssociation.OutputInversion

open Scoped.Local (Alternative Head Observe ObservedStep)
open Scoped.Local.Async

private abbrev Menu := Head (Fin 2) String Unit (Fin 4)
private abbrev Act := Action (Fin 2) String Unit
private abbrev Linear := Path Act
private abbrev BranchTree := Tree (Fin 2) String Unit

private def send (peer : Fin 2) (label : String) : Act :=
  ⟨.send, peer, label, []⟩

private def leftHead (state : Fin 4) : Menu :=
  match state.val with
  | 0 => .choice .send 0 ⟨"a", [], 1⟩ [⟨"b", [], 2⟩]
  | 1 => .choice .send 1 ⟨"x", [], 3⟩ []
  | 2 => .choice .send 1 ⟨"y", [], 3⟩ []
  | _ => .end

private def rightHead (state : Fin 4) : Menu :=
  match state.val with
  | 0 => .choice .send 1 ⟨"x", [], 1⟩ [⟨"y", [], 2⟩]
  | 1 => .choice .send 0 ⟨"a", [], 3⟩ []
  | 2 => .choice .send 0 ⟨"b", [], 3⟩ []
  | _ => .end

private def observes (heads : Fin 4 → Menu) : Observe (Fin 2) String Unit (Fin 4) :=
  fun state head => heads state = head

private theorem functional (heads : Fin 4 → Menu) : (observes heads).Functional :=
  fun {_ _ _} first last => first.symm.trans last

private def sendThen (peer : Fin 2) (label : String) (next : Linear) : Linear :=
  .cons (send peer label) next

private theorem left_paths {path : Linear} (followed : Follows (observes leftHead) 0 path) :
    path = sendThen 0 "a" (sendThen 1 "x" .end) ∨
    path = sendThen 0 "b" (sendThen 1 "y" .end) := by
  rcases (Follows.eq_1 _ _ _).mp followed with ⟨_, ended⟩ | ⟨action, after, first, moved, suffix⟩
  · cases ended
  · rcases action with ⟨direction, peer, label, sorts⟩
    obtain ⟨head, observed, step⟩ := moved
    have root : head = .choice .send 0 ⟨"a", [], 1⟩ [⟨"b", [], 2⟩] := observed.symm
    subst head
    cases step with
    | choose member =>
      rcases List.mem_cons.mp member with same | other
      · cases same
        obtain ⟨tail, head, followedTail⟩ := Follows.singleton_head (functional leftHead)
          (state := 1) (child := 3) (direction := .send) (peer := 1) (label := "x") (sorts := []) rfl suffix
        have ended : tail = .end := (Follows.end_head (functional leftHead) (state := 3) rfl).mp followedTail
        have continuation : path.tail = sendThen 1 "x" .end :=
          head.trans (congrArg (Path.cons (send 1 "x")) ended)
        exact .inl ((Path.eq_cons first).trans (congrArg (Path.cons (send 0 "a")) continuation))
      · have same := List.mem_singleton.mp other
        cases same
        obtain ⟨tail, head, followedTail⟩ := Follows.singleton_head (functional leftHead)
          (state := 2) (child := 3) (direction := .send) (peer := 1) (label := "y") (sorts := []) rfl suffix
        have ended : tail = .end := (Follows.end_head (functional leftHead) (state := 3) rfl).mp followedTail
        have continuation : path.tail = sendThen 1 "y" .end :=
          head.trans (congrArg (Path.cons (send 1 "y")) ended)
        exact .inr ((Path.eq_cons first).trans (congrArg (Path.cons (send 0 "b")) continuation))

private theorem right_path {tree : BranchTree} (pruned : Prunes .receive (observes rightHead) 0 tree)
    {first last : Act} {middle : Fin 4} (firstSend : first.direction = .send) (lastSend : last.direction = .send)
    (openBranch : ObservedStep (observes rightHead) first.direction first.peer first.label first.sorts 0 middle)
    (finishBranch : ObservedStep (observes rightHead) last.direction last.peer last.label last.sorts middle 3) :
    Follows Tree.observes tree (.cons first (.cons last .end)) := by
  have sendRetained {action : Act} (sending : action.direction = .send) : action.direction ≠ .receive := by
    rw [sending]
    decide
  obtain ⟨middleTree, firstStep, stillPruned⟩ :=
    pruned.retained_step (functional rightHead) (sendRetained firstSend) openBranch
  obtain ⟨endTree, lastStep, atEnd⟩ :=
    stillPruned.retained_step (functional rightHead) (sendRetained lastSend) finishBranch
  obtain ⟨path, maximal⟩ := Tree.exists_path endTree
  have ended : path = .end := (Follows.end_head (functional rightHead) (state := 3) rfl).mp (atEnd.source_path maximal)
  subst path
  exact FollowTrace.prepend_path (trace := [first, last]) (.cons firstStep (.cons lastStep .empty)) maximal

private theorem crossed (request response : String) :
    Refines (sendThen 0 request (sendThen 1 response .end))
      (sendThen 1 response (sendThen 0 request .end)) := by
  refine Refines.of_step (.matchAction (send 0 request) [send 1 response] _ _ ?_ ?_ ?_)
  · intro action member
    obtain rfl := List.mem_singleton.mp member
    exact .inr (by decide : (0 : Fin 2) ≠ 1)
  · intro _ _ _
    exact Iff.rfl
  · exact Refines.refl _

/-- Each output label on the left can choose its own branch at the earlier
send to the other peer on the right. -/
theorem dependent_output_choices :
    AsyncSub (observes leftHead) (observes rightHead) 0 0 := by
  intro left leftPruning right rightPruning
  obtain ⟨path, follows⟩ := Tree.exists_path left
  rcases left_paths (leftPruning.source_path follows) with rfl | rfl
  · refine ⟨_, _, follows, ?_, crossed "a" "x"⟩
    exact right_path rightPruning (first := send 1 "x") (last := send 0 "a") rfl rfl
      ⟨_, rfl, .choose List.mem_cons_self⟩ ⟨_, rfl, .choose List.mem_cons_self⟩
  · refine ⟨_, _, follows, ?_, crossed "b" "y"⟩
    exact right_path rightPruning (first := send 1 "y") (last := send 0 "b") rfl rfl
      ⟨_, rfl, .choose (List.mem_cons_of_mem _ List.mem_cons_self)⟩ ⟨_, rfl, .choose List.mem_cons_self⟩

/-- No candidate retained hole on the right has an output menu containing
both of the subtype's initial labels, as required by Lemma 16(1). -/
theorem no_common_retained_menu :
    ∀ state : Fin 4, ¬ ("a" ∈ (rightHead state).alternatives.map Alternative.label ∧
      "b" ∈ (rightHead state).alternatives.map Alternative.label) := by
  decide

theorem selected_output_has_context {label : String} {next : Fin 4}
    (moves : ObservedStep (observes leftHead) .send 0 label [] 0 next) :
    OutputContext Eq (observes rightHead) 0 label [] 0 := by
  obtain ⟨tree, pruning⟩ := Prunes.exists_of_progress (observe := observes leftHead) (invariant := fun _ => True)
    (fun state _ => ⟨leftHead state, rfl, fun _ _ => trivial⟩) .send (state := next) trivial
  exact OutputContext.of_selected_send Eq (observes rightHead) 0 label []
    (valid := fun _ => True) (fun state _ => ⟨rightHead state, rfl, fun _ _ => trivial⟩)
    (AsyncSubSubsort.of_existing Eq (fun _ => rfl) dependent_output_choices) moves pruning trivial

private def asGraph (head : Fin 4 → Menu) : Scoped.Local.Graph (Fin 2) String Unit :=
  ⟨Fin 4, List.finRange 4, List.mem_finRange, inferInstance, 0, head⟩

/-- The counterexample is also an ordinary scoped local subtyping judgment. -/
theorem scoped_dependent_output_choices :
    AsyncSubtype ((asGraph leftHead).reify (0 : Fin 4)) ((asGraph rightHead).reify (0 : Fin 4)) := by
  intro left leftPruning right rightPruning
  exact dependent_output_choices left ((reify_prunes_iff (asGraph leftHead) (0 : Fin 4) .send left).mp leftPruning)
    right ((reify_prunes_iff (asGraph rightHead) (0 : Fin 4) .receive right).mp rightPruning)

/-- In the reified supertype, no state reachable by any finite sequence
offers both labels in the same observed menu. -/
theorem no_scoped_common_menu {trace : List Act} {residual : Scoped.Local (Fin 2) String Unit 0}
    (walk : FollowTrace Scoped.Local.observes trace ((asGraph rightHead).reify (0 : Fin 4)) residual)
    {head : Head (Fin 2) String Unit (Scoped.Local (Fin 2) String Unit 0)}
    (observed : Scoped.Local.observes residual head) :
    ¬ ("a" ∈ head.alternatives.map Alternative.label ∧ "b" ∈ head.alternatives.map Alternative.label) := by
  obtain ⟨linked, root, exposes⟩ := (asGraph rightHead).reify_respects_heads (0 : Fin 4)
  have linkedAtEnd {trace : List Act} {first last : Scoped.Local (Fin 2) String Unit 0}
      (walk : FollowTrace Scoped.Local.observes trace first last) :
      ∀ {state}, linked first state → ∃ after, linked last after := by
    induction walk with
    | empty => exact fun relation => ⟨_, relation⟩
    | @cons event start middle remaining finish moved _ ih =>
      intro state relation
      obtain ⟨resume, seen, continues⟩ := exposes relation
      obtain ⟨head, headShown, step⟩ := moved
      obtain rfl := Scoped.Local.observes_functional headShown seen
      have present : ∃ original ∈ ((asGraph rightHead).head state).alternatives,
          resume original.next = middle := by
        have offered : ∃ alternative ∈ (((asGraph rightHead).head state).map resume).alternatives,
            alternative.next = middle := by
          generalize ((asGraph rightHead).head state).map resume = targetHead at step ⊢
          cases step with
          | choose member => exact ⟨_, member, rfl⟩
        obtain ⟨alternative, member, same⟩ := offered
        rw [Head.alternatives_map] at member
        obtain ⟨original, inMenu, rfl⟩ := List.mem_map.mp member
        exact ⟨original, inMenu, same⟩
      obtain ⟨original, _, rfl⟩ := present
      exact ih (continues original.next)
  obtain ⟨state, relation⟩ := linkedAtEnd walk root
  obtain ⟨resume, seen, _⟩ := exposes relation
  obtain rfl := Scoped.Local.observes_functional observed seen
  simp only [Head.map_labels]
  exact no_common_retained_menu state

end Mpst.Examples.AsyncAssociation.OutputInversion
