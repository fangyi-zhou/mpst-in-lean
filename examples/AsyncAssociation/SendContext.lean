import Mpst.Scoped.AsyncAssociationSendContext

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Local
open Scoped.Local.Async

private abbrev Endpoint := Tree (Fin 2) String Unit
private abbrev Act := Action (Fin 2) String Unit

private def done : Endpoint := Tree.graft .end
private def exit : Act := ⟨.send, 0, "Exit", []⟩
private def result : Act := ⟨.send, 1, "Result", []⟩

private def send (action : Act) (next : Endpoint) : Endpoint :=
  Tree.graft (.choice .send action.peer ⟨action.label, action.sorts, next⟩ [])

private def earlier : Endpoint :=
  Tree.graft (.choice .send 0 ⟨"Quit", [], done⟩ [⟨"Exit", [], send result done⟩])

private theorem single_step (action : Act) (next : Endpoint) :
    ObservedStep Tree.observes .send action.peer action.label action.sorts (send action next) next :=
  ⟨_, Tree.head_graft _, .choose List.mem_cons_self⟩

private theorem pruned_done {resolve : Direction} {tree : Endpoint}
    (pruned : Prunes resolve Tree.observes done tree) : Follows Tree.observes tree .end := by
  obtain ⟨_, sees, rule⟩ := pruned.heads
  rw [Tree.observes_functional sees (Tree.head_graft _)] at rule
  generalize root : tree.head = visible at rule
  cases rule
  exact (Follows.end_head Tree.observes_functional root).mpr rfl

private theorem local_path {tree : Endpoint} (pruned : Prunes .send Tree.observes (send result (send exit done)) tree) :
    Follows Tree.observes tree (.cons result (.cons exit .end)) := by
  obtain ⟨alt, present, next, firstStep, successor⟩ :=
    pruned.selected_action Tree.observes_functional (Tree.head_graft _)
  obtain rfl := List.mem_singleton.mp present
  obtain ⟨alt, present, _, secondStep, leaf⟩ :=
    successor.selected_action Tree.observes_functional (Tree.head_graft _)
  obtain rfl := List.mem_singleton.mp present
  exact FollowTrace.prepend_path (trace := [result, exit]) (.cons firstStep (.cons secondStep .empty))
    (pruned_done leaf)

private theorem reference_path {reference tree : Endpoint} (pruned : Prunes .receive Tree.observes reference tree)
    (chooses : ObservedStep Tree.observes .send 0 "Exit" [] reference (send result done)) :
    Follows Tree.observes tree (.cons exit (.cons result .end)) := by
  obtain ⟨_, firstStep, successor⟩ := pruned.retained_step Tree.observes_functional (by decide) chooses
  obtain ⟨_, secondStep, leaf⟩ := successor.retained_step Tree.observes_functional (by decide)
    (single_step result done)
  exact FollowTrace.prepend_path (trace := [exit, result]) (.cons firstStep (.cons secondStep .empty))
    (pruned_done leaf)

private theorem anticipation {reference : Endpoint}
    (chooses : ObservedStep Tree.observes .send 0 "Exit" [] reference (send result done)) :
    AsyncSubSubsort Eq Tree.observes Tree.observes (send result (send exit done)) reference := by
  intro _ left _ right
  refine ⟨_, _, local_path left, reference_path right chooses, ?_⟩
  apply RefinesSubsort.of_step Eq
  apply Refinement.SubsortRule.matchAction result result [exit] (.cons exit .end) .end
  · exact Action.Subsort.refl Eq (fun _ => rfl) result
  · intro prior present
    obtain rfl := List.mem_singleton.mp present
    exact .inr (by decide)
  · exact fun _ _ _ => Iff.rfl
  · exact RefinesSubsort.of_existing Eq (fun _ => rfl) (Refines.refl _)

/-- The optimized endpoint sends Result first. The residual reference
keeps Exit and drops Quit, which cannot supply Result. -/
example : AsyncSubSubsort Eq Tree.observes Tree.observes (send exit done) (send exit done) := by
  let kept : Alternative String Unit Endpoint := ⟨"Exit", [], send result done⟩
  have cut : SendContext Eq Tree.observes 1 "Result" [] earlier (send exit done) := by
    refine .earlierOutput (kept := kept) (remaining := []) (fun _ => done) (by decide)
      (Tree.head_graft _) (Tree.head_graft _) ?_ ?_ ?_
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      change SendContextWith Eq Tree.observes 1 "Result" []
        (fun _ state => ¬ OutputContext Eq Tree.observes 1 "Result" [] state) _ (send result done) done
      have seen : Tree.observes (send result done) (.choice .send 1 ⟨"Result", [], done⟩ []) := Tree.head_graft _
      exact .send seen (by simp) List.mem_cons_self rfl .nil
    · intro alt old missing context
      rcases List.mem_cons.mp old with rfl | rest
      · have ending : Tree.observes done .end := Tree.head_graft _
        cases context with
        | output seen _ _ _ | input seen _ | otherOutput _ seen _ _ =>
          cases Tree.observes_functional seen ending
      · obtain rfl := List.mem_singleton.mp rest
        exact missing List.mem_cons_self
  exact cut.residual_subtype Eq Tree.observes 1 "Result" [] Tree.observes_functional (valid := fun _ => True)
    (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
    (anticipation ⟨_, Tree.head_graft _, .choose (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    (single_step result _) trivial

private def loopHeads : Fin 3 → Head (Fin 2) String Unit (Fin 3) :=
  fun state => if state = 0 then .choice .send 0 ⟨"Again", [], 0⟩ [⟨"Exit", [], 1⟩]
  else if state = 1 then .choice .send 1 ⟨"Result", [], 2⟩ []
  else .end

private def looping : Endpoint := Tree.ofHeads loopHeads 0
private def loopExit : Endpoint := Tree.ofHeads loopHeads 1
private def loopDone : Endpoint := Tree.ofHeads loopHeads 2

private theorem visible_loop :
    Tree.observes looping (.choice .send 0 ⟨"Again", [], looping⟩ [⟨"Exit", [], loopExit⟩]) := by
  exact Tree.head_ofHeads loopHeads 0

private theorem available_in_loop : OutputContext Eq Tree.observes 1 "Result" [] looping := by
  have atExit : Tree.observes loopExit (.choice .send 1 ⟨"Result", [], loopDone⟩ []) :=
    Tree.head_ofHeads loopHeads 1
  exact .otherOutput (by decide) visible_loop (List.mem_cons_of_mem _ List.mem_cons_self)
    (.output atExit List.mem_cons_self rfl .nil)

private theorem loop_done_eq : loopDone = done := Tree.ofHeads_eq_graft loopHeads 2

private theorem loop_exit_eq : loopExit = send result done := by
  have wired : loopExit = send result loopDone := Tree.ofHeads_eq_graft loopHeads 1
  exact wired.trans (congrArg (send result) loop_done_eq)

private theorem looping_refined : AsyncSubSubsort Eq Tree.observes Tree.observes (send result (send exit done)) looping :=
  anticipation (loop_exit_eq ▸ ⟨_, visible_loop, .choose (List.mem_cons_of_mem _ List.mem_cons_self)⟩)

/-- The existential output context can use Exit immediately. A finite cut
that retains every branch supplying Result would also have to retain
Again, and repeat the same cut inside it. -/
theorem finite_maximal_cut_can_fail :
    OutputContext Eq Tree.observes 1 "Result" [] looping ∧
      AsyncSubSubsort Eq Tree.observes Tree.observes (send result (send exit done)) looping ∧
      ¬ ∃ residual, SendContext Eq Tree.observes 1 "Result" [] looping residual := by
  refine ⟨available_in_loop, looping_refined, ?_⟩
  rintro ⟨residual, cut⟩
  have disagree {history : List Act} {before after : Endpoint}
      (cut : SendContextWith Eq Tree.observes 1 "Result" []
        (fun _ state => ¬ OutputContext Eq Tree.observes 1 "Result" [] state) history before after) :
      before = looping → False := by
    induction cut with
    | send visible _ _ _ _ =>
      intro same
      rw [same] at visible
      cases Tree.observes_functional visible visible_loop
    | earlierInput _ visible _ _ _ =>
      intro same
      rw [same] at visible
      cases Tree.observes_functional visible visible_loop
    | @earlierOutput _ _ _ _ _ firstKept _ keptRest next _ visible _ _ _ dropped ih =>
      intro same
      rw [same] at visible
      cases Tree.observes_functional visible visible_loop
      let again : Alternative String Unit Endpoint := ⟨"Again", [], looping⟩
      by_cases kept : again ∈ firstKept :: keptRest
      · exact ih again kept rfl
      · exact dropped again List.mem_cons_self kept available_in_loop
  exact disagree cut rfl

/-- The finite cut after Result keeps Exit. Every match that first takes
Again conflicts with the subtype continuation's first FIFO output. -/
theorem finite_cut_with_fifo_rejection :
    AsyncSubSubsort Eq Tree.observes Tree.observes (send exit done) (send exit done) := by
  let again : Act := ⟨.send, 0, "Again", []⟩
  let discard (history : List Act) (_ : Endpoint) : Prop := history = [again]
  let exitBranch : Alternative String Unit Endpoint := ⟨"Exit", [], loopExit⟩
  let progress (tree : Endpoint) (_ : True) :
      ∃ head, Tree.observes tree head ∧ ∀ alt ∈ head.alternatives, True :=
    ⟨tree.head, rfl, fun _ _ => trivial⟩
  have cut : SendContextWith Eq Tree.observes 1 "Result" [] discard [] looping (send exit done) := by
    refine .earlierOutput (kept := exitBranch) (remaining := []) (fun _ => done) (by decide)
      visible_loop (Tree.head_graft _) ?_ ?_ ?_
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · intro alt present
      obtain rfl := List.mem_singleton.mp present
      change SendContextWith Eq Tree.observes 1 "Result" [] discard _ loopExit done
      rw [loop_exit_eq]
      have head : Tree.observes (send result done) (.choice .send 1 ⟨"Result", [], done⟩ []) := Tree.head_graft _
      exact .send head (by simp) List.mem_cons_self rfl .nil
    · intro alt offered absent
      rcases List.mem_cons.mp offered with rfl | rest
      · rfl
      · obtain rfl := List.mem_singleton.mp rest
        exact (absent List.mem_cons_self).elim
  apply SendContextWith.residual_subtype Eq Tree.observes 1 "Result" [] Tree.observes_functional
    (valid := fun _ => True) progress looping_refined (single_step result _) cut ?_ trivial
  intro leftTree leftPrunes history state bad _
  obtain ⟨root, pruned⟩ := Prunes.exists_of_progress progress .receive (state := state) trivial
  refine ⟨root, pruned, ?_⟩
  have same : history = [again] := bad
  subst history
  apply RejectsOutputMatch.of_fifo Eq 1 "Result" [] (channel := (.send, 0)) (trace := [again.erasePayloads])
  · exact .take ⟨rfl, rfl⟩ .empty
  · intro path follows forbidden
    have seen : Tree.observes (send exit done) (.choice .send 0 ⟨"Exit", [], done⟩ []) := Tree.head_graft _
    obtain ⟨alt, present, _, moved, _⟩ := leftPrunes.selected_action Tree.observes_functional seen
    obtain rfl := List.mem_singleton.mp present
    obtain ⟨tail, rfl, _⟩ := follows.singleton_head Tree.observes_functional (leftPrunes.forced_choice moved)
    rw [Path.map_cons] at forbidden
    have on : exit.erasePayloads.OnChannel (.send, 0) := ⟨rfl, rfl⟩
    have same := (ChannelPrefix.cons_on on).mp forbidden
    exact (by decide : ("Again" : String) ≠ "Exit") (congrArg Action.label same.1)

end Mpst.Examples.AsyncAssociation
