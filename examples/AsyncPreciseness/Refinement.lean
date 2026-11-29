import Mpst.Scoped.AsyncChannelOrder
import Mpst.Scoped.AsyncRefutationPrefix
import Mpst.Scoped.AsyncPruningSchedule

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

private theorem delayedWrongPong_refutes (count : Nat) :
    ¬ Refines (delayedWrongPong count) (.cons notice pongForever) := by
  let key : Mpst.Direction × Fin 3 := (.receive, 1)
  have onPong : pong.OnChannel key := ⟨rfl, rfl⟩
  have onWrong : wrongPong.OnChannel key := ⟨rfl, rfl⟩
  have offNotice : ¬ notice.OnChannel key := fun same => (by decide : (2 : Fin 3) ≠ 1) same.2
  have leftPrefix (n : Nat) : ChannelPrefix key (delayedWrongPong n) (List.replicate n pong ++ [wrongPong]) := by
    induction n with
    | zero => exact .take onWrong .empty
    | succ n ih =>
      rw [delayedWrongPong, List.replicate_succ, Path.prepend_cons, List.cons_append]
      exact .take onPong ih
  have rightRefuses (n : Nat) : ¬ ChannelPrefix key pongForever (List.replicate n pong ++ [wrongPong]) := by
    induction n with
    | zero =>
      intro recorded
      rw [← pongForever_cons] at recorded
      have equal : wrongPong = pong := ((ChannelPrefix.cons_on onPong).mp recorded).1
      exact (by decide : ("Wrong" : String) ≠ "Pong") (congrArg Action.label equal)
    | succ n ih =>
      intro recorded
      rw [List.replicate_succ, List.cons_append, ← pongForever_cons] at recorded
      exact ih ((ChannelPrefix.cons_on onPong).mp recorded).2
  intro related
  exact rightRefuses count ((ChannelPrefix.cons_off offNotice).mp (related.channel_prefix_forward (leftPrefix count)))

private theorem removesWrongPong (count : Nat) :
    Path.Restricts count (delayedWrongPong count) (delayedNotice count) := by
  induction count with
  | zero =>
    intro direction peer present
    exact Path.occurs_cons.mpr (.inr present)
  | succ count ih =>
    rw [delayedWrongPong, delayedNotice, List.replicate_succ, Path.prepend_cons, Path.prepend_cons]
    exact ⟨rfl, by simpa only [Path.cons_tail, delayedWrongPong, delayedNotice] using ih⟩

-- Every path in the family fails against the same target. For each depth,
-- one of its failing paths admits a refining replacement even with the
-- suffix action-set bound. Thus common finite cuts need a separate argument.
example :
    (∀ count, ¬ Refines (delayedWrongPong count) (.cons notice pongForever)) ∧
      (∀ depth, ∃ count replacement,
        Path.Restricts depth (delayedWrongPong count) replacement ∧
          Refines replacement (.cons notice pongForever)) :=
  ⟨delayedWrongPong_refutes, fun depth =>
    ⟨depth, delayedNotice depth, removesWrongPong depth, delayedNotice_refines depth⟩⟩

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
