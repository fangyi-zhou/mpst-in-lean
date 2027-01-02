import Mpst.Scoped.Async.Association.Send.Bounds
import Mpst.Scoped.Async.Association.Send.Lifting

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

private theorem loop_labels : looping.DistinctLabels := by
  let known (tree : Endpoint) := tree = looping ∨ tree = loopExit ∨ tree = loopDone
  apply Tree.DistinctLabels.coinduct known ?_ looping (.inl rfl)
  rintro tree (rfl | rfl | rfl)
  · rw [show looping.head = _ from visible_loop]
    refine ⟨by simp [Head.alternatives], ?_⟩
    intro alt offered
    rcases List.mem_cons.mp offered with rfl | rest
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp rest
      exact .inr (.inl rfl)
  · rw [loopExit, Tree.head_ofHeads]
    change (["Result"] : List String).Nodup ∧ ∀ alt ∈ ([⟨"Result", [], loopDone⟩] : List (Alternative String Unit Endpoint)), known alt.next
    refine ⟨by simp, ?_⟩
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact .inr (.inr rfl)
  · rw [loopDone, Tree.head_ofHeads]
    simp [loopHeads, Head.map, Head.alternatives]

/-- Compactness supplies a common match bound for the recursive
reference directly from its subtype judgment. -/
theorem recursive_match_bound :
    ∃ height, ∀ left, Prunes .send Tree.observes (send exit done) left →
      ∀ right, Prunes .receive Tree.observes looping right →
        SelectedOutputMatch Eq 1 "Result" [] (· < height) left right := by
  have stopValid : done.DistinctLabels :=
    Tree.DistinctLabels.of_head (Tree.head_graft .end) (by simp [Head.alternatives])
      (by simp [Head.alternatives])
  have exitValid : (send exit done).DistinctLabels := by
    refine Tree.DistinctLabels.of_head (Tree.head_graft _) (by simp [Head.alternatives]) ?_
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact stopValid
  exact looping_refined.bounded_selected_outputs Tree.observes_functional Tree.observes_functional
    (single_step result (send exit done))
    (fun pruning => pruning.distinct_labels_of exitValid (fun holds seen => holds.heads seen))
    (fun pruning => pruning.distinct_labels_of loop_labels (fun holds seen => holds.heads seen))

/-- A height of two suffices for the loop. Its Again branch can still
produce Result, but the one remaining position cannot reach it. -/
theorem bounded_cut_in_recursive_loop :
    (¬ OutputContextWithin Eq Tree.observes 1 "Result" [] 1 looping) ∧
    ∃ residual, SendContextWithin Eq Tree.observes 1 "Result" []
      (NoOutputWithinRemaining Eq 1 "Result" [] 2) 2 [] looping residual ∧
      residual.DistinctLabels ∧ AsyncSubSubsort Eq Tree.observes Tree.observes (send exit done) residual := by
  constructor
  · intro within
    cases within with
    | output visible _ _ _ | input visible _ => cases Tree.observes_functional visible visible_loop
    | otherOutput _ _ _ shorter => cases shorter
  have progress (tree : Endpoint) (_ : True) : ∃ head, Tree.observes tree head ∧ ∀ alt ∈ head.alternatives, True :=
    ⟨tree.head, rfl, fun _ _ => trivial⟩
  apply cancellation_of_bounded_matches loop_labels (Prunes.exists_of_progress progress .send trivial)
  intro left leftPrunes right rightPrunes
  have exitHead : Tree.observes (send exit done) (.choice .send 0 ⟨"Exit", [], done⟩ []) := Tree.head_graft _
  obtain ⟨choice, present, _, moved, prunedEnd⟩ := leftPrunes.selected_action Tree.observes_functional exitHead
  obtain rfl := List.mem_singleton.mp present
  have following := FollowTrace.prepend_path (trace := [exit]) (.cons moved .empty) (pruned_done prunedEnd)
  have selectExit : ObservedStep Tree.observes .send 0 "Exit" [] looping (send result done) :=
    loop_exit_eq ▸ ⟨_, visible_loop, .choose (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  exact ⟨result, [exit], .cons exit .end, .end, by decide, Action.Subsort.refl Eq (fun _ => rfl) result,
    (fun act member => by
      obtain rfl := List.mem_singleton.mp member
      exact .inr (by decide)), reference_path rightPrunes selectExit, following,
    RefinesSubsort.of_existing Eq (fun _ => rfl) (Refines.refl _)⟩

namespace VisibleChoice

open Scoped.Async (State Alternatives Event ChannelProjection)
open Scoped.Async.Association (FiniteRuntime Projects StepWith SubsortedStep)
open Scoped.Control (MenuMatches)

private abbrev Runtime := State (Fin 3) String Unit 0
private abbrev LocalTree := Tree (Fin 3) String Unit
private abbrev Branch := Alternative String Unit LocalTree
private abbrev Trace := List (Action (Fin 3) String Unit)

private def resultMessage : Communication (Fin 3) String Unit := ⟨0, 2, by decide, "Result", []⟩
private def resultChannel := Global.channel resultMessage
private def leaf : Runtime := .branch (.ready resultChannel) "Result" [] .end .nil
private def sent : Runtime := .branch (.pending resultChannel 0) "Result" [] .end .nil
private def stopped : LocalTree := Tree.graft .end
private def wantsResult : LocalTree := Tree.graft (.choice .send 2 ⟨"Result", [], stopped⟩ [])
private def resultQueue : List (Fin 3 × (String × List Unit)) := [(2, ("Result", []))]

private theorem resultAtHead : Projects Tree.observes 0 leaf [] wantsResult :=
  .of_head (fun off => nomatch off) (fun _ => rfl) .branch
    (.readyActive (.readySend rfl) (Tree.head_graft _) (.refl _) (.cons (.terminated (Tree.head_graft _)) .nil))

private theorem cancelLeaf {history : Trace} {reject : Trace → LocalTree → Prop} {original : LocalTree}
    (projected : Projects Tree.observes 0 leaf [] original) :
    ∃ updated, Projects Tree.observes 0 sent resultQueue updated ∧
      SendContextWith Eq Tree.observes 2 "Result" [] reject history original updated := by
  have channel : ChannelProjection (Event.mk .send resultMessage).toCfsm.channel leaf [] :=
    .ready (fun _ => rfl) .end .nil
  exact projected.send_head_sender_with (message := resultMessage) .here .nil (by decide) channel

private def quit : Branch := ⟨"Quit", [], stopped⟩
private def exitBranch : Branch := ⟨"Exit", [], wantsResult⟩
private def choosing : LocalTree := Tree.graft (.choice .send 1 quit [exitBranch])
private def selection : Scoped.Channel (Fin 3) := ⟨0, 1, by decide⟩
private def offers : Runtime := .branch (.ready selection) "Quit" [] .end (.cons "Exit" [] leaf .nil)
private def retainedExit : Runtime := .branch (.ready selection) "Exit" [] sent .nil
private def rejectQuit (history : Trace) (_ : LocalTree) : Prop := history = [⟨.send, 1, "Quit", []⟩]

/-- The global send and cancellation witness both retain Exit and drop Quit. -/
theorem visible_output_keeps_only_exit : SubsortedStep Eq ⟨.send, resultMessage⟩ offers retainedExit ∧
    ∃ updated, Projects Tree.observes 0 retainedExit resultQueue updated ∧
      SendContextWith Eq Tree.observes 2 "Result" [] rejectQuit [] choosing updated := by
  have branches : MenuMatches (fun next type => Projects Tree.observes 0 next [] type)
      [quit, exitBranch] (.cons "Quit" [] .end (.cons "Exit" [] leaf .nil)) :=
    .cons (.terminated (Tree.head_graft _)) (.cons resultAtHead .nil)
  have advanceChild : ∀ alt ∈ [quit, exitBranch], alt.label = "Exit" →
      ∀ {child index}, Scoped.Async.At alt.label alt.sorts child index (.cons "Quit" [] .end (.cons "Exit" [] leaf .nil)) →
      Projects Tree.observes 0 child [] alt.next →
      ∃ residual updated, SubsortedStep Eq ⟨.send, resultMessage⟩ child residual ∧
        Projects Tree.observes 0 residual resultQueue updated ∧
        SendContextWith Eq Tree.observes 2 "Result" [] rejectQuit [⟨.send, 1, alt.label, alt.sorts⟩] alt.next updated := by
    intro alt member kept child index picked projected
    rcases List.mem_cons.mp member with rfl | tail
    · exact ((by decide : ("Quit" : String) ≠ "Exit") kept).elim
    · obtain rfl := List.mem_singleton.mp tail
      have offered := picked.alternative_mem
      have same : child = leaf := by simpa [exitBranch, Branches.alternatives] using offered
      subst child
      obtain ⟨updated, projects, cut⟩ := cancelLeaf projected
      exact ⟨sent, updated, .send .here .nil, projects, cut⟩
  have rejectChild : ∀ alt ∈ [quit, exitBranch], alt.label ≠ "Exit" →
      rejectQuit [⟨.send, 1, alt.label, alt.sorts⟩] alt.next := by
    intro alt member dropped
    rcases List.mem_cons.mp member with rfl | tail
    · rfl
    · exact (dropped (by rw [List.mem_singleton.mp tail]; rfl)).elim
  obtain ⟨residual, updated, moved, projected, cut⟩ := Projects.send_through_visible_ready
    (subsort := Eq) (message := resultMessage) (canReject := rejectQuit) (queue := []) (history := [])
    (endpoint := choosing) (channel := selection) (.readySend rfl) (Tree.head_graft _) (.refl _)
    branches (by decide) (fun _ => by decide) (fun alt => alt.label = "Exit")
    ⟨exitBranch, by simp, rfl⟩ (fun direction => nomatch direction) advanceChild rejectChild
  change StepWith (Scoped.Async.Association.PayloadSubsort Eq) (Event.mk .send resultMessage) offers residual at moved
  cases moved with
  | underReady different _ => exact (different rfl).elim
  | anticipateSend _ _ menu =>
    cases menu with
    | keep impossible _ => cases impossible
    | discard tail =>
      cases tail with
      | discard empty => cases empty
      | keep child empty =>
        cases empty
        cases child with
        | underReady different _ => exact (different rfl).elim
        | anticipateSend _ different _ => exact (different rfl).elim
        | send chosen _ =>
          cases chosen with
          | here => exact ⟨.anticipateSend rfl (by decide) (.discard (.keep (.send .here .nil) .nil)), updated, projected, cut⟩
          | there impossible => cases impossible

private def leftBranch : Branch := ⟨"Left", [], wantsResult⟩
private def rightBranch : Branch := ⟨"Right", [], wantsResult⟩
private def waiting : LocalTree := Tree.graft (.choice .receive 1 rightBranch [leftBranch])
private def inputChannel : Scoped.Channel (Fin 3) := ⟨1, 0, by decide⟩
private def waitingGlobal : Runtime := .branch (.ready inputChannel) "Left" [] leaf (.cons "Right" [] leaf .nil)

/-- Both inputs survive the send, in the sender's original display order. -/
theorem visible_input_preserves_local_order : ∃ residual updated left right,
    SubsortedStep Eq ⟨.send, resultMessage⟩ waitingGlobal residual ∧
    Projects Tree.observes 0 residual resultQueue updated ∧
    Tree.observes updated (.choice .receive 1 ⟨"Right", [], right⟩ [⟨"Left", [], left⟩]) := by
  have branches : MenuMatches (fun next type => Projects Tree.observes 0 next [] type)
      [leftBranch, rightBranch] (.cons "Left" [] leaf (.cons "Right" [] leaf .nil)) :=
    .cons resultAtHead (.cons resultAtHead .nil)
  have advanceChild : ∀ (alt : Branch), ∀ {child index},
      Scoped.Async.At alt.label alt.sorts child index (.cons "Left" [] leaf (.cons "Right" [] leaf .nil)) →
      Projects Tree.observes 0 child [] alt.next →
      ∃ residual updated, SubsortedStep Eq ⟨.send, resultMessage⟩ child residual ∧
        Projects Tree.observes 0 residual resultQueue updated ∧
        SendContextWith Eq Tree.observes 2 "Result" [] (fun _ _ => False) [⟨.receive, 1, alt.label, alt.sorts⟩]
          alt.next updated := by
    intro alt child index picked projected
    have offered := picked.alternative_mem
    have same : child = leaf := by
      simp only [Branches.alternatives, List.mem_cons, List.not_mem_nil, or_false, Alternative.mk.injEq] at offered
      exact offered.elim (fun left => left.2.2) (fun right => right.2.2)
    subst child
    obtain ⟨updated, projects, cut⟩ := cancelLeaf projected
    exact ⟨sent, updated, .send .here .nil, projects, cut⟩
  have seen : Tree.observes waiting (.choice .receive 1 rightBranch [leftBranch]) := Tree.head_graft _
  obtain ⟨residual, updated, moved, projected, cut⟩ := Projects.send_through_visible_ready
    (subsort := Eq) (message := resultMessage) (canReject := fun _ _ => False) (queue := []) (history := [])
    (channel := inputChannel) (.readyReceive rfl) seen (List.Perm.swap _ _ _)
    branches (by decide) (fun direction => nomatch direction) (fun _ => True)
    ⟨leftBranch, List.mem_cons_self, trivial⟩ (fun _ _ _ => trivial)
    (fun alt _ _ {_ _} picked => advanceChild alt picked) (fun _ _ rejected => rejected trivial)
  cases cut with
  | send exposed _ _ _ _ => cases Tree.observes_functional exposed seen
  | earlierOutput _ _ exposed _ _ _ _ => cases Tree.observes_functional exposed seen
  | earlierInput next exposed after _ =>
    obtain ⟨_, rfl, rfl, rfl⟩ := Local.Head.choice.inj (Tree.observes_functional exposed seen)
    exact ⟨residual, updated, next leftBranch, next rightBranch, moved, projected, after⟩

private def onlyRight : LocalTree := Tree.graft (.choice .receive 1 rightBranch [])
private def afterWaiting : LocalTree := Tree.graft (.choice .receive 1 ⟨"Right", [], stopped⟩ [⟨"Left", [], stopped⟩])

private theorem stoppedDistinct : stopped.DistinctLabels :=
  Tree.DistinctLabels.of_head (Tree.head_graft _) (by simp [Head.alternatives]) (by simp [Head.alternatives])

private theorem resultDistinct : wantsResult.DistinctLabels := by
  refine Tree.DistinctLabels.of_head (Tree.head_graft _) (by simp [Head.alternatives]) ?_
  intro alt present
  change alt ∈ [⟨"Result", [], stopped⟩] at present
  obtain rfl := List.mem_singleton.mp present
  exact stoppedDistinct

private theorem waitingCut : SendContextWith Eq Tree.observes 2 "Result" [] (fun _ _ => False) [] waiting afterWaiting := by
  have seen : Tree.observes waiting (.choice .receive 1 rightBranch [leftBranch]) := Tree.head_graft _
  have afterSeen : Tree.observes afterWaiting (.choice .receive 1 ⟨"Right", [], stopped⟩ [⟨"Left", [], stopped⟩]) := Tree.head_graft _
  refine .earlierInput (fun _ => stopped) seen afterSeen ?_
  intro alt offered
  have next : alt.next = wantsResult := by
    rcases List.mem_cons.mp offered with rfl | tail
    · rfl
    · obtain rfl := List.mem_singleton.mp tail
      rfl
  rw [next]
  have sendsResult : Tree.observes wantsResult (.choice .send 2 ⟨"Result", [], stopped⟩ []) := Tree.head_graft _
  exact .send sendsResult (by simp) List.mem_cons_self rfl .nil

private theorem waitingDistinct {child : LocalTree} (valid : child.DistinctLabels) :
    (Tree.graft (.choice .receive (1 : Fin 3) ⟨"Right", [], child⟩ [⟨"Left", [], child⟩])).DistinctLabels := by
  refine Tree.DistinctLabels.of_head (Tree.head_graft _) ?_ ?_
  · change (["Right", "Left"] : List String).Nodup
    decide
  · intro alt offered
    change alt ∈ [⟨"Right", [], child⟩, ⟨"Left", [], child⟩] at offered
    rcases List.mem_cons.mp offered with rfl | tail
    · exact valid
    · obtain rfl := List.mem_singleton.mp tail
      exact valid

/-- When the operand accepts only Right, cancelling the common output
keeps just Right in that operand even though the merged view accepts Left. -/
theorem cancellation_restricts_to_one_input_branch :
    ∃ updated, Local.HalfSub Tree.observes Tree.observes afterWaiting updated ∧
      ∃ child, Tree.observes updated (.choice .receive 1 ⟨"Right", [], child⟩ []) := by
  have operandSeen : Tree.observes onlyRight (.choice .receive 1 rightBranch []) := Tree.head_graft _
  have seen : Tree.observes waiting (.choice .receive 1 rightBranch [leftBranch]) := Tree.head_graft _
  have same : Local.HalfSub Tree.observes Tree.observes wantsResult wantsResult :=
    Local.HalfSub.refl (invariant := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) trivial
  have below : Local.HalfSub Tree.observes Tree.observes waiting onlyRight := by
    apply Local.HalfSub.of_heads seen operandSeen (.receive ?_)
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact ⟨rightBranch, List.mem_cons_self, rfl, rfl, same⟩
  have operandValid : onlyRight.DistinctLabels := by
    refine Tree.DistinctLabels.of_head operandSeen (by simp [Head.alternatives]) ?_
    intro alt offered
    change alt ∈ [rightBranch] at offered
    obtain rfl := List.mem_singleton.mp offered
    exact resultDistinct
  obtain ⟨updated, restricted, compared, _⟩ := waitingCut.of_halfSupertype below
    (waitingDistinct resultDistinct) (waitingDistinct stoppedDistinct) operandValid
  refine ⟨updated, compared, ?_⟩
  cases restricted with
  | send exposed _ _ _ _ => cases Tree.observes_functional exposed operandSeen
  | earlierOutput _ _ exposed _ _ _ _ => cases Tree.observes_functional exposed operandSeen
  | earlierInput next exposed after _ =>
    obtain ⟨_, rfl, rfl, rfl⟩ := Local.Head.choice.inj (Tree.observes_functional exposed operandSeen)
    exact ⟨next rightBranch, after⟩

private def hiddenChannel : Scoped.Channel (Fin 3) := ⟨1, 2, by decide⟩
private def hiddenChoice : Runtime :=
  .branch (.ready hiddenChannel) "RouteL" [] waitingGlobal (.cons "RouteR" [] waitingGlobal .nil)
private def hiddenSource : Runtime := .branch (.pending hiddenChannel 0) "Go" [] hiddenChoice .nil

/-- Result passes a pending message, a hidden choice, and a visible
input choice. Its projected continuation still accepts both inputs. -/
theorem hidden_choice_preserves_cancelled_sender : ∃ residual updated,
    SubsortedStep Eq ⟨.send, resultMessage⟩ hiddenSource residual ∧
    Projects Tree.observes 0 residual resultQueue updated ∧
    Local.HalfSub Tree.observes Tree.observes afterWaiting updated := by
  have seen : Tree.observes waiting (.choice .receive 1 rightBranch [leftBranch]) := Tree.head_graft _
  have inputBranches : MenuMatches (fun next type => Projects Tree.observes 0 next [] type)
      [leftBranch, rightBranch] (.cons "Left" [] leaf (.cons "Right" [] leaf .nil)) :=
    .cons resultAtHead (.cons resultAtHead .nil)
  have waitingProjects : Projects Tree.observes 0 waitingGlobal [] waiting :=
    Projects.of_visible_ready (.readyReceive rfl) seen (List.Perm.swap _ _ _) inputBranches
  have waitingValid : waiting.DistinctLabels := waitingDistinct resultDistinct
  have reflexive : Local.HalfSub Tree.observes Tree.observes waiting waiting :=
    Local.HalfSub.refl (invariant := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) trivial
  obtain ⟨merged, merge, covered⟩ := FullMerge.trees_of_common (operands := [waiting, waiting])
    (by simp) waitingValid (by simp [waitingValid]) (by simpa using reflexive)
  have readyProjects : Projects Tree.observes 0 hiddenChoice [] merged :=
    .of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
      (.readyHidden (by decide) (by decide) (.cons waitingProjects (.cons waitingProjects .nil)) merge)
  have projected : Projects Tree.observes 0 hiddenSource [] merged :=
    .of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
      (.pendingHidden (by decide) (by decide) readyProjects)
  obtain ⟨candidate, cut, below, candidateValid⟩ := waitingCut.of_halfSupertype covered
    waitingValid (waitingDistinct stoppedDistinct) merge.distinct_trees.1
  have leafFifo : ChannelProjection (Event.mk .send resultMessage).toCfsm.channel leaf [] :=
    .ready (fun _ => rfl) .end .nil
  have inputFifo : ChannelProjection (Event.mk .send resultMessage).toCfsm.channel waitingGlobal [] :=
    .ready (fun _ => rfl) leafFifo (.cons leafFifo .nil)
  have fifo : ChannelProjection (Event.mk .send resultMessage).toCfsm.channel hiddenSource [] :=
    .pending .here (.ready (fun _ => rfl) inputFifo (.cons inputFifo .nil))
  have leafFinite : FiniteRuntime leaf := .ready .end .nil
  have inputFinite : FiniteRuntime waitingGlobal := .ready leafFinite (.cons leafFinite .nil)
  have finite : FiniteRuntime hiddenSource := .pending (.ready inputFinite (.cons inputFinite .nil))
  obtain ⟨residual, updated, moved, projects, _, compared⟩ := projected.send_of_cancellation
    (fun _ => rfl) cut candidateValid (by decide) finite.balancedWith fifo
  exact ⟨residual, updated, moved, projects, below.trans Tree.observes_functional compared⟩

end VisibleChoice

end Mpst.Examples.AsyncAssociation
