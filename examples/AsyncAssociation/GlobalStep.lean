import Mpst.Scoped.AsyncAssociationSendOther

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Async (Event Phase State)
open Scoped.Async.Association

private abbrev Runtime := State (Fin 3) String Unit 0

private def control (label : String) : Communication (Fin 3) String Unit :=
  ⟨0, 1, by decide, label, []⟩

private def data : Communication (Fin 3) String Unit :=
  ⟨0, 2, by decide, "Data", []⟩

private def acknowledgement : Communication (Fin 3) String Unit :=
  ⟨1, 2, by decide, "Ack", []⟩

private def ready (message : Communication (Fin 3) String Unit)
    (next : State (Fin 3) String Unit depth) : State (Fin 3) String Unit depth :=
  .branch (.ready (Global.channel message)) message.label message.payloads next .nil

private def pending (message : Communication (Fin 3) String Unit)
    (next : State (Fin 3) String Unit depth) : State (Fin 3) String Unit depth :=
  .branch (.pending (Global.channel message) 0) message.label message.payloads next .nil

/-- The receiver of an earlier unsent control may send on another channel. -/
example : Step (depth := 0) ⟨.send, acknowledgement⟩
    (ready (control "Left") (ready acknowledgement .end))
    (ready (control "Left") (pending acknowledgement .end)) :=
  .underReady (by decide) (.keep (.send .here rfl) .nil)

/-- The receiver of a pending control may send before consuming that control. -/
example : Step (depth := 0) ⟨.send, acknowledgement⟩
    (pending (control "Left") (ready acknowledgement .end))
    (pending (control "Left") (pending acknowledgement .end)) :=
  .underPending (.inl rfl) (.send .here rfl)

/-- An early send may keep either branch when it is available in both. -/
theorem distinct_residuals_for_one_send :
    let source : Runtime :=
      .branch (.ready (Global.channel (control "Left"))) "Left" [] (ready data .end)
        (.cons "Right" [] (ready data .end) .nil)
    ∃ first last, Step ⟨.send, data⟩ source first ∧ Step ⟨.send, data⟩ source last ∧ first ≠ last := by
  refine ⟨ready (control "Left") (pending data .end), ready (control "Right") (pending data .end), ?_, ?_, ?_⟩
  · exact .anticipateSend rfl (by decide) (.keep (.send .here rfl) (.discard .nil))
  · exact .anticipateSend rfl (by decide) (.discard (.keep (.send .here rfl) .nil))
  · intro same
    have labels := congrArg (fun term : Runtime => match term with
      | .branch _ label _ _ _ => label
      | _ => "") same
    exact (by decide : "Left" ≠ "Right") labels

/-- Role 1 is outside the channel of the anticipated send. Dropping the
right branch widens its input projection and preserves its empty queue. -/
theorem anticipated_send_widens_bystander :
    let after := ready (control "Left") (pending data (.end : Runtime))
    let ended := Local.Async.Tree.graft (.end : Local.Head (Fin 3) String Unit _)
    let original := Local.Async.Tree.graft (.choice .receive 0 ⟨"Left", [], ended⟩ [⟨"Right", [], ended⟩])
    ∃ updatedType, Projects Local.Async.Tree.observes 1 after [] updatedType ∧
      Local.HalfSub Local.Async.Tree.observes Local.Async.Tree.observes original updatedType ∧
      ∃ child, Local.Async.Tree.observes updatedType (.choice .receive 0 ⟨"Left", [], child⟩ []) := by
  intro after ended original
  let source : Runtime :=
    .branch (.ready (Global.channel (control "Left"))) "Left" [] (ready data .end)
      (.cons "Right" [] (ready data .end) .nil)
  have ends : Local.Async.Tree.DistinctLabels ended :=
    .of_head (Local.Async.Tree.head_graft _) (by decide) (by intro _ absent; cases absent)
  have distinct : Local.Async.Tree.DistinctLabels original := by
    apply Local.Async.Tree.DistinctLabels.of_head (Local.Async.Tree.head_graft _)
    · decide
    · intro alt offered
      rcases List.mem_cons.mp offered with rfl | tail
      · exact ends
      · obtain rfl := List.mem_singleton.mp tail
        exact ends
  have child : Projects Local.Async.Tree.observes 1 (ready data (.end : Runtime)) [] ended := by
    have merged : Local.FullMerge Local.Async.Tree.observes [ended] ended :=
      Local.FullMerge.singleton (valid := Local.Async.Tree.DistinctLabels)
        (fun tree valid => ⟨tree.head, rfl, valid.heads rfl⟩) ends
    exact .of_head (fun _ => Local.Async.Tree.head_graft _) (fun _ => rfl) .branch
      (.readyHidden (by decide) (by decide) (.cons (.terminated (Local.Async.Tree.head_graft _)) .nil) merged)
  have projection : Projects Local.Async.Tree.observes 1 source [] original :=
    .of_head (fun off => nomatch off) (fun _ => rfl) .branch
      (.readyActive (.readyReceive rfl) (Local.Async.Tree.head_graft _) (.refl _) (.cons child (.cons child .nil)))
  have step : Step ⟨.send, data⟩ source after :=
    .anticipateSend rfl (by decide) (.keep (.send .here rfl) (.discard .nil))
  obtain ⟨updatedType, projects, compared, _⟩ := projection.send_bystander distinct step rfl (by decide) (by decide)
  refine ⟨updatedType, projects, compared, ?_⟩
  obtain ⟨_, _, head, exposes, view⟩ := projects.heads
  obtain rfl := exposes.unique Term.Exposes.branch
  cases view with
  | readyActive visible seen order paired =>
    cases visible with
    | readySend impossible => cases (by decide : (1 : Fin 3) ≠ 0) impossible
    | readyReceive _ =>
      cases paired with
      | cons _ other =>
        cases other
        obtain ⟨rfl, rfl⟩ := List.cons.inj (List.perm_singleton.mp order)
        exact ⟨_, seen⟩
  | readyHidden _ hidden _ _ => exact (hidden rfl).elim

/-- The en-route context may never skip the head of the same FIFO. -/
example (after : Runtime) :
    ¬ Step ⟨.receive, control "Right"⟩
      (pending (control "Left") (pending (control "Right") .end)) after := by
  intro step
  have label := (pending_receive_eq rfl rfl step).1
  exact (by decide : "Right" ≠ "Left") label

private def recursivePending : Runtime :=
  .mu (pending (control "Left") (.var 0))

example : count (Global.channel (control "Left")) recursivePending = none := by decide

private def vacuousPending : Runtime :=
  .mu (pending (control "Left") .end)

example : count (Global.channel (control "Left")) vacuousPending = some 1 := by decide

example : count (Global.channel (control "Left")) (.end : Runtime) = some 0 :=
  (count_step (accepts := Eq) (tracked := Global.channel (control "Left")) (event := ⟨.receive, control "Left"⟩)
    (before := vacuousPending) (amount := 1) (.unfold .receive) (by decide)).1

example :
    count (Global.channel (control "Left")) (depth := 0) (ready (control "Left") (pending (control "Left") .end)) = none := by
  decide

private def disagreeingCounts : Runtime :=
  .branch (.ready (Global.channel (control "Left"))) "Left" [] (pending data .end)
    (.cons "Right" [] .end .nil)

example : count (Global.channel data) disagreeingCounts = none := by decide

private def unbalancedLoop : Runtime :=
  .mu (.branch (.ready (Global.channel (control "Again"))) "Again" [] (.var 0)
    (.cons "Exit" [] (ready data .end) .nil))

private def setup : Communication (Fin 3) String Unit :=
  ⟨2, 0, by decide, "Setup", []⟩

/-- A finite source depth for every participant does not imply finite depth
in the residuals. The first send exposes role 2's unbounded depth. -/
example : (∀ role : Fin 3, participantDepth role (ready setup unbalancedLoop) ≠ none) ∧
    ¬ Balanced (ready setup unbalancedLoop) := by
  refine ⟨by decide, ?_⟩
  intro balanced
  have walked : Run Step [⟨.send, setup⟩] (ready setup unbalancedLoop) (pending setup unbalancedLoop) :=
    .cons (.send .here rfl) .empty
  obtain ⟨amount, finite⟩ := balanced walked 2 (by decide)
  have unbounded : participantDepth 2 (pending setup unbalancedLoop) = none := by decide
  rw [unbounded] at finite
  cases finite

private def twoPending : Runtime :=
  pending (control "Left") (pending data .end)

example : messageDepth (Global.channel data) twoPending = some 2 := by decide

example : ∃ depth, messageDepth (Global.channel data) (pending data (.end : Runtime)) = some depth ∧ depth ≤ 2 := by
  apply messageDepth_step (accepts := Eq) (event := ⟨.receive, control "Left"⟩) (before := twoPending) .receive
  · exact .inr (by decide)
  · decide

example : participantDepth 2 twoPending = some 2 := by decide

example : ∃ depth, participantDepth 2 (pending data (.end : Runtime)) = some depth ∧ depth ≤ 2 := by
  apply participantDepth_step (accepts := Eq) (event := ⟨.receive, control "Left"⟩) (before := twoPending) .receive
  · decide
  · decide

end Mpst.Examples.AsyncAssociation
