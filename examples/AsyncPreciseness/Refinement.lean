import Mpst.Scoped.AsyncChannelOrder
import Mpst.Scoped.AsyncRefutationPrefix
import Mpst.Scoped.AsyncPruningSchedule
import Mpst.Scoped.AsyncRegularDecomposition
import Mpst.Process.AsyncRecursiveRefutation

namespace Mpst.Examples.AsyncPreciseness

open Mpst.Scoped.Local.Async

private abbrev Event := Action (Fin 3) String Unit

private def ping : Event := ⟨.send, 1, "Ping", []⟩
private def pong : Event := ⟨.receive, 1, "Pong", []⟩
private def notice : Event := ⟨.receive, 2, "Notice", []⟩

-- Ping can be sent before receiving Pong, even on the same channel pair.
example : Refines (Path.prepend [ping, pong] .end) (Path.prepend [pong, ping] .end) := by
  apply Refines.of_step
  exact .matchAction ping [pong] (Path.prepend [pong] .end) .end
    (by intro action member; obtain rfl := List.mem_singleton.mp member; exact .inl rfl)
    (fun _ _ _ => Iff.rfl) (Refines.refl _)

private def pongForever : Path Event :=
  ⟨fun _ => some pong, fun _ stopped => by cases stopped⟩

-- Repeating Pong forever cannot forget an initial input from another peer.
private theorem forgot_notice : ¬ Refines pongForever (.cons notice pongForever) := by
  intro related
  have present : (Path.cons notice pongForever).Occurs (fun a => a.direction = .receive ∧ a.peer = 2) :=
    ⟨0, notice, rfl, rfl, rfl⟩
  obtain ⟨_, event, found, _, peer⟩ := (related.sameActions .receive 2).mpr present
  have same : pong = event := Option.some.inj found
  subst event
  exact (by decide : (1 : Fin 3) ≠ 2) peer

private def delayedNotice (count : Nat) : Path Event :=
  Path.prepend (List.replicate count pong) (.cons notice pongForever)

private theorem pongForever_cons : Path.cons pong pongForever = pongForever := by
  apply Path.ext
  funext index
  cases index <;> rfl

private theorem delayedNotice_occurs (count : Nat) (test : Event → Prop) :
    (delayedNotice count).Occurs test ↔ (Path.cons notice pongForever).Occurs test := by
  rw [delayedNotice, Path.occurs_prepend]
  constructor
  · rintro (⟨event, queued, satisfies⟩ | already)
    · obtain rfl := List.eq_of_mem_replicate queued
      exact ⟨1, pong, rfl, satisfies⟩
    · exact already
  · exact Or.inr

private theorem delayedNotice_refines (count : Nat) :
    Refines (delayedNotice count) (Path.cons notice pongForever) := by
  induction count with
  | zero => exact Refines.refl _
  | succ count ih =>
    rw [delayedNotice, List.replicate_succ, Path.prepend_cons]
    change Refines (Path.cons pong (delayedNotice count)) (Path.cons notice pongForever)
    have reordered : Path.prepend [notice] (Path.cons pong pongForever) =
        Path.cons notice pongForever := by rw [pongForever_cons]; rfl
    rw [← reordered]
    apply Refines.of_step
    refine .matchAction pong [notice] (delayedNotice count) pongForever ?_ ?_ ih
    · intro action present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨rfl, by decide⟩
    · intro _ direction peer
      exact delayedNotice_occurs count (fun action => action.direction = direction ∧ action.peer = peer)

private theorem delayedNotice_prefix (count : Nat) :
    ∀ index, index < count → (delayedNotice count).atIndex index = pongForever.atIndex index := by
  induction count with
  | zero => intro index impossible; omega
  | succ count ih =>
    intro index before
    cases index with
    | zero => rfl
    | succ index =>
      change (delayedNotice count).atIndex index = pongForever.atIndex index
      exact ih index (Nat.lt_of_succ_lt_succ before)

-- A missing input may be delayed past any finite inspection bound.
-- The original refutation then disappears despite agreement up to that bound.
example :
    ¬ Refines pongForever (Path.cons notice pongForever) ∧
      ∀ count, ∃ replacement : Path Event,
        (∀ index, index < count → replacement.atIndex index = pongForever.atIndex index) ∧
        Refines replacement (Path.cons notice pongForever) :=
  ⟨forgot_notice, fun count => ⟨delayedNotice count, delayedNotice_prefix count, delayedNotice_refines count⟩⟩

private def wrongPong : Event := ⟨.receive, 1, "Wrong", []⟩

private def delayedWrongPong (count : Nat) : Path Event :=
  Path.prepend (List.replicate count pong) (.cons wrongPong (.cons notice pongForever))

private theorem removesWrongPong (count : Nat) :
    Path.Restricts count (delayedWrongPong count) (delayedNotice count) := by
  induction count with
  | zero =>
    intro direction peer present
    exact Path.occurs_cons.mpr (.inr present)
  | succ count ih =>
    rw [delayedWrongPong, delayedNotice, List.replicate_succ, Path.prepend_cons, Path.prepend_cons]
    exact ⟨rfl, by simpa only [Path.cons_tail, delayedWrongPong, delayedNotice] using ih⟩

private inductive DelayState where
  | delay | notify | repeatPong
  deriving DecidableEq

private def delayGraph : Mpst.Scoped.Local.Graph (Fin 3) String Unit where
  State := DelayState
  states := [.delay, .notify, .repeatPong]
  allStates := by
    intro state
    cases state <;> simp
  stateEq := inferInstance
  start := .delay
  head
    | .delay => .choice .receive 1 ⟨"Pong", [], .delay⟩ [⟨"Wrong", [], .notify⟩]
    | .notify => .choice .receive 2 ⟨"Notice", [], .repeatPong⟩ []
    | .repeatPong => .choice .receive 1 ⟨"Pong", [], .repeatPong⟩ []

private abbrev delayTree := Tree.ofHeads delayGraph.head

private theorem delayPrunes (state : DelayState) (resolve : Mpst.Direction)
    (retained : resolve = .send ∨ state ≠ .delay) :
    Prunes resolve delayGraph.observe state (delayTree state) := by
  let related (state : DelayState) tree := tree = delayTree state ∧ (resolve = .send ∨ state ≠ .delay)
  apply Prunes.coinduct resolve delayGraph.observe related ?_ state _ ⟨rfl, retained⟩
  rintro state _ ⟨rfl, allowed⟩
  refine ⟨delayGraph.head state, rfl, ?_⟩
  rw [Tree.head_ofHeads]
  cases state <;> rcases resolve with _ | _
  · exact .retain (by decide) (.cons rfl rfl ⟨rfl, .inl rfl⟩ (.cons rfl rfl ⟨rfl, .inl rfl⟩ .nil))
  · exact (allowed.elim (by decide) (fun impossible => impossible rfl)).elim
  · exact .retain (by decide) (.cons rfl rfl ⟨rfl, .inl rfl⟩ .nil)
  · apply Pruning.Rule.select
    intro alt member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, .inr (by decide)⟩
  · exact .retain (by decide) (.cons rfl rfl ⟨rfl, .inl rfl⟩ .nil)
  · apply Pruning.Rule.select
    intro alt member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, .inr (by decide)⟩

private theorem delayCons {event : Event} {state next : DelayState} {path : Path Event}
    (step : Mpst.Scoped.Local.ObservedStep delayGraph.observe event.direction event.peer event.label event.sorts state next)
    (walked : Follows delayGraph.observe next path) :
    Follows delayGraph.observe state (Path.cons event path) :=
  (Follows.eq_1 _ _ _).mpr (.inr ⟨_, next, rfl, step, walked⟩)

private theorem pongGraphPath : Follows delayGraph.observe DelayState.repeatPong pongForever := by
  apply Follows.coinduct delayGraph.observe (fun state path => state = DelayState.repeatPong ∧ path = pongForever) ?_ _ _ ⟨rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact .inr ⟨pong, DelayState.repeatPong, rfl, ⟨_, rfl, .choose List.mem_cons_self⟩, rfl, rfl⟩

private theorem noticeGraphPath : Follows delayGraph.observe DelayState.notify (Path.cons notice pongForever) :=
  delayCons ⟨_, rfl, .choose List.mem_cons_self⟩ pongGraphPath

private theorem delayedWrongGraphPath (count : Nat) : Follows delayGraph.observe DelayState.delay (delayedWrongPong count) := by
  induction count with
  | zero => exact delayCons ⟨_, rfl, .choose (List.mem_cons_of_mem _ List.mem_cons_self)⟩ noticeGraphPath
  | succ count ih =>
    rw [delayedWrongPong, List.replicate_succ, Path.prepend_cons]
    exact delayCons ⟨_, rfl, .choose List.mem_cons_self⟩ ih

private theorem delayHead {path : Path Event} (follows : Follows delayGraph.observe DelayState.delay path) :
    (path.atIndex 0 = some pong ∧ Follows delayGraph.observe DelayState.delay path.tail) ∨
      path.atIndex 0 = some wrongPong := by
  rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, ended⟩ | ⟨⟨dir, who, label, sorts⟩, next, seen, ⟨_, visible, moved⟩, continues⟩
  · cases ended
  · change delayGraph.head DelayState.delay = _ at visible
    subst_vars
    cases moved with
    | choose member =>
      rcases List.mem_cons.mp member with same | later
      · cases same
        exact .inl ⟨seen, continues⟩
      · have same := List.mem_singleton.mp later
        cases same
        exact .inr seen

private theorem delayOnlyPong {path : Path Event} (follows : Follows delayGraph.observe DelayState.delay path)
    (neverWrong : ¬ path.Occurs (· = wrongPong)) : path = pongForever := by
  apply Path.ext
  funext index
  induction index generalizing path with
  | zero =>
    exact (delayHead follows).elim And.left (fun wrong => (neverWrong ⟨0, wrongPong, wrong, rfl⟩).elim)
  | succ index ih =>
    rcases delayHead follows with ⟨_, tail⟩ | wrong
    · exact ih tail (fun ⟨i, event, seen, isWrong⟩ => neverWrong ⟨i + 1, event, seen, isWrong⟩)
    · exact (neverWrong ⟨0, wrongPong, wrong, rfl⟩).elim

private theorem noWrongAfterNotice : ¬ (Path.cons notice pongForever).Occurs (· = wrongPong) := by
  rw [Path.occurs_cons]
  rintro (same | ⟨_, _, visible, rfl⟩)
  · exact (by decide : ("Notice" : String) ≠ "Wrong") (congrArg Action.label same)
  · exact (by decide : ("Pong" : String) ≠ "Wrong") (congrArg Action.label (Option.some.inj visible))

private theorem onlyNoticePath {path : Path Event} (follows : Follows Tree.observes (delayTree .notify) path) :
    Path.cons notice pongForever = path := by
  apply (delayPrunes .notify .receive (.inr (by decide))).unique_path_of_resolved_actions
    (noticeGraphPath.of_bisimilar delayGraph.observe_functional (graph_bisimilar_unfolding delayGraph _)) follows
  intro index action seen
  cases index <;> exact congrArg Action.direction (Option.some.inj seen).symm

private theorem delayOnlyReceives {state : DelayState} {path : Path Event}
    (follows : Follows delayGraph.observe state path) {index : Nat} {action : Event}
    (seen : path.atIndex index = some action) : action.direction = .receive := by
  induction index generalizing state path with
  | zero =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨first, _, head, ⟨_, visible, step⟩, _⟩
    · rw [ended] at seen
      cases seen
    · obtain rfl := Option.some.inj (seen.symm.trans head)
      change delayGraph.head state = _ at visible
      obtain ⟨direction, peer, label, sorts⟩ := action
      cases state <;> subst_vars <;> cases step <;> rfl
  | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, _⟩ | ⟨_, _, _, _, tail⟩
    · rw [Path.eq_end ended] at seen
      cases seen
    · exact ih tail seen

private theorem delayRejects {first last : Path Event}
    (walks : Follows delayGraph.observe DelayState.delay first)
    (tested : Follows delayGraph.observe DelayState.notify last) : ¬ Refines first last := by
  intro related
  rw [← onlyNoticePath (tested.of_bisimilar delayGraph.observe_functional
    (graph_bisimilar_unfolding delayGraph _))] at related
  have noWrong : ¬ first.Occurs (· = wrongPong) := fun occurs =>
    noWrongAfterNotice (related.occurs_signature_forward occurs)
  exact forgot_notice (delayOnlyPong walks noWrong ▸ related)

/-- A finite graph comparison fails, yet every pair of its prunings
has failing paths whose cut restrictions admit a refining pair, at any
proposed uniform depths. -/
theorem delayedWrongPong_has_no_uniform_cuts : delayGraph.WellFormed ∧
    ¬ AsyncSub delayGraph.observe delayGraph.observe DelayState.delay DelayState.notify ∧
    ∀ output input, Prunes .send delayGraph.observe DelayState.delay output →
      Prunes .receive delayGraph.observe DelayState.notify input →
      ∀ leftDepth rightDepth, ∃ first last candidate target,
        Follows Tree.observes output first ∧ Follows Tree.observes input last ∧
        Path.Restricts leftDepth first candidate ∧ Path.Restricts rightDepth last target ∧ Refines candidate target := by
  refine ⟨?_, ?_, ?_⟩
  · intro state
    cases state <;> decide
  · apply AsyncSub.not_iff.mpr
    let out := delayPrunes .delay .send (.inl rfl)
    let inp := delayPrunes .notify .receive (.inr (by decide))
    exact ⟨_, out, _, inp, fun _ _ walks tested => delayRejects (out.source_path walks) (inp.source_path tested)⟩
  · intro output input out inp leftDepth rightDepth
    have walks := delayedWrongGraphPath leftDepth
    have kept := out.retained_path delayGraph.observe_functional walks (by
      rintro ⟨index, action, seen, sending⟩
      cases sending.symm.trans (delayOnlyReceives walks seen))
    obtain ⟨tested, follows⟩ := Tree.exists_path input
    have same := onlyNoticePath ((inp.source_path follows).of_bisimilar delayGraph.observe_functional
      (graph_bisimilar_unfolding delayGraph _))
    subst tested
    have sameAtCut (depth : Nat) (path : Path Event) : Path.Restricts depth path path := by
      induction depth generalizing path with
      | zero => exact fun _ _ seen => seen
      | succ depth ih => exact ⟨rfl, ih path.tail⟩
    exact ⟨delayedWrongPong leftDepth, Path.cons notice pongForever, delayedNotice leftDepth,
      Path.cons notice pongForever,
      kept, follows, removesWrongPong leftDepth, sameAtCut rightDepth _, delayedNotice_refines leftDepth⟩

open Mpst.Process (characteristic_typed)

/-- The graph with no uniform cuts still gives a fair FIFO liveness
counterexample through its characteristic programs. -/
theorem delayedWrongPong_nonlive_replacement :
    ∃ context : Mpst.Process.Sync.Context 3 String (fun _ : Unit => Unit),
      context.hole = 0 ∧
      Mpst.Process.Async.Accepts context Mpst.Cfsm.emptyQueues (delayGraph.reify .notify) ∧
      ¬ Mpst.Process.Async.LiveReplacementAt context Mpst.Cfsm.emptyQueues
        (delayGraph.reify .delay) (delayGraph.reify .notify) := by
  have valid (state : DelayState) : (delayGraph.reify state).guarded ∧ (delayGraph.reify state).distinctLabels ∧
      Mpst.Scoped.Global.peersDistinct 0 (delayGraph.reify state) :=
    ⟨delayGraph.reify_guarded state, delayGraph.reify_distinct delayedWrongPong_has_no_uniform_cuts.1 state,
      delayGraph.reify_peersDistinct 0 (by
        intro state direction peer first rest visible
        cases state <;> cases visible <;> decide) state⟩
  apply Mpst.Process.Async.exists_nonlive_replacement_of_separating_tester
    (candidate := delayGraph.reify .delay) (policy := delayGraph.reify .delay)
    (tester := delayGraph.reify .notify) (fun _ => ())
    (characteristic_typed (fun _ => ()) _) (characteristic_typed (fun _ => ()) _)
    (valid .delay) (valid .notify) (valid .notify) (.inl rfl)
  intro first last walks tested
  exact delayRejects
    (walks.of_bisimilar Mpst.Scoped.Local.observes_functional (delayGraph.reify_bisimilar _))
    (tested.of_bisimilar Mpst.Scoped.Local.observes_functional (delayGraph.reify_bisimilar _))

private def stop : Event := ⟨.send, 1, "Stop", []⟩

-- Two distinct labels on one outgoing channel cannot change FIFO order.
example : ¬ Refines (Path.prepend [ping, stop] .end) (Path.prepend [stop, ping] .end) := by
  have failed : TerminalFailure (Path.prepend [ping, stop] .end) (Path.prepend [stop, ping] .end) :=
    .barrier ping stop (.cons stop .end) (.cons ping .end) []
      (by simp) (by simp [Action.CanOvertake, ping, stop])
      (fun same => (by decide : ("Stop" : String) ≠ "Ping") (congrArg Action.label same))
  exact (Refutes.blocked failed.no_rule).not_refines

private def loopingSender : Mpst.Scoped.Local (Fin 3) String Unit 0 :=
  .mu (.branch (.send, 1) "Ping" [] (.var 0) (.cons "Stop" [] (.var 0) .nil))

-- A single-output pruning can select different labels on recursive visits.
example : ∃ tree residual, Prunes .send Mpst.Scoped.Local.observes loopingSender tree ∧
    FollowTrace Tree.observes [ping, stop] tree residual := by
  have chosen : Mpst.Run (fun (event : Event) =>
      Mpst.Scoped.Local.Step event.direction event.peer event.label event.sorts)
      [ping, stop] loopingSender loopingSender :=
    .cons (.unfold .selectHead) (.cons (.unfold (.selectTail .here)) .empty)
  exact exists_pruning_of_local_run (by decide) (by decide) chosen

private def alternating (index : Nat) : Option (Event × Nat) :=
  some ((if index % 2 = 0 then ping else stop), index + 1)

-- A single pruning can retain the choices along the entire infinite run.
example : ∃ tree path, Prunes .send Mpst.Scoped.Local.observes loopingSender tree ∧
    Follows Tree.observes tree path ∧ path.Extends (Path.unfold alternating 0) := by
  obtain ⟨invariant, active, validated⟩ := Mpst.Scoped.Local.validated_observations (type := loopingSender)
    (by decide) (by decide)
  apply Prunes.exists_following_schedule (invariant := invariant) Mpst.Scoped.Local.observes_functional
    ?_ .send (fun _ => loopingSender) alternating ?_ 0 active
  · intro state ready
    obtain ⟨head, visible, _, continuations⟩ := validated state ready
    exact ⟨head, visible, continuations⟩
  · intro i event next fired
    have same := (Prod.mk.inj (Option.some.inj fired)).1
    by_cases parity : i % 2 = 0
    · rw [ite_eq_left parity] at same
      subst event
      exact Mpst.Scoped.Local.observes_step_iff.mpr (.unfold .selectHead)
    · rw [ite_eq_right parity] at same
      subst event
      exact Mpst.Scoped.Local.observes_step_iff.mpr (.unfold (.selectTail .here))

end Mpst.Examples.AsyncPreciseness
