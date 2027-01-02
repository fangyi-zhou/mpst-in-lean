import Mpst.Scoped.Async.Association.Step
import Mpst.Scoped.Async.Projection.Queue

namespace Mpst.Scoped.Async.Association

variable {n depth : Nat} {Label SortName : Type}
variable {accepts : List SortName → List SortName → Prop}

local notation "Runtime" => State (Fin n) Label SortName depth
local notation "Action" => Event (Fin n) Label SortName

open QueueProjection (advance ReadyToReceive)

private theorem fifo_permission {event : Action} {channel : Channel (Fin n)}
    (permitted : PermitsUnderPending event channel) :
    event.toCfsm.direction = .send ∨ event.toCfsm.channel ≠ fifoChannel channel := by
  rcases permitted with sending | different
  · exact .inl sending
  · exact .inr (fun same => different (fifoChannel_eq_iff.mp same))

private theorem ready_after {event : Action} {tracked : Cfsm.Channel n}
    {channel : Channel (Fin n)} {messages : List (Label × List SortName)}
    (empty : tracked = fifoChannel channel → messages = [])
    (sendsAway : event.direction = .send → event.toCfsm.channel ≠ fifoChannel channel) :
    tracked = fifoChannel channel → advance event.toCfsm tracked messages = [] := by
  intro onReady
  rw [empty onReady]
  by_cases active : tracked = event.toCfsm.channel
  · cases direction : event.toCfsm.direction with
    | receive => simp [advance, active, direction]
    | send => exact (sendsAway direction (active.symm.trans onReady)).elim
  · simp [advance, active]

private theorem step_projects_channel {event : Action} {before after : Runtime}
    (moved : StepWith accepts event before after) (tracked : Cfsm.Channel n)
    {messages : List (Label × List SortName)}
    (projected : ChannelProjection tracked before messages) :
    ChannelProjection tracked after (advance event.toCfsm tracked messages) ∧
    ReadyToReceive event.toCfsm tracked messages := by
  revert messages
  refine StepWith.rec
    (motive_1 := fun event before after _ => ∀ {messages},
      ChannelProjection tracked before messages →
      ChannelProjection tracked after (advance event.toCfsm tracked messages) ∧
      ReadyToReceive event.toCfsm tracked messages)
    (motive_2 := fun event _ before after _ => ∀ {messages},
      AlternativesProjection tracked before messages →
      AlternativesProjection tracked after (advance event.toCfsm tracked messages) ∧
      (∀ {label sorts first rest}, after = .cons label sorts first rest →
        ReadyToReceive event.toCfsm tracked messages))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ _ selected _ _ projected
    cases projected with
    | ready empty first rest =>
      have picked := (AlternativesProjection.cons first rest).at selected
      exact ⟨QueueProjection.head_send empty ▸ .pending .here picked, by intro _ impossible; cases impossible⟩
  · intro _ _ messages projected
    cases projected with
    | pending selected continuation =>
      cases selected
      exact ⟨QueueProjection.head_receive.1.symm ▸ continuation, QueueProjection.head_receive.2⟩
  · intro _ _ _ _ ih messages projected
    cases projected with
    | mu original =>
      exact ih (initial_unfold original ▸ initial_projects_channel tracked original.unfold)
  · intro _ _ _ _ _ _ event channel different _ ih messages projected
    cases projected with
    | ready empty first rest =>
      obtain ⟨branches, ready⟩ := ih (.cons first rest)
      cases branches with
      | cons first' rest' =>
        refine ⟨.ready (ready_after empty ?_) first' rest', ready rfl⟩
        intro sending same
        apply different
        simpa [Event.subject, sending, Event.toCfsm, fifoChannel] using congrArg Cfsm.Channel.sender same
  · intro _ _ _ _ _ _ _ _ _ _ _ different _ ih messages projected
    cases projected with
    | ready empty first rest =>
      obtain ⟨branches, ready⟩ := ih (.cons first rest)
      cases branches with
      | cons first' rest' =>
        refine ⟨.ready (ready_after empty ?_) first' rest', ready rfl⟩
        intro _ same
        exact different (congrArg Cfsm.Channel.receiver same)
  · intro _ _ label sorts event channel permitted _ ih messages projected
    cases projected with
    | pending selected continuation =>
      cases selected
      obtain ⟨next, ready⟩ := ih continuation
      have allowed := fifo_permission permitted
      rename_i buffered
      have update := QueueProjection.advance_prepend event.toCfsm tracked (fifoChannel channel) (label, sorts) buffered allowed
      exact ⟨update.symm ▸ .pending .here next,
        QueueProjection.readyToReceive_prepend event.toCfsm tracked (fifoChannel channel) (label, sorts) _ allowed ready⟩
  · intro _ _ _ _
    exact ⟨.nil, fun impossible => nomatch impossible⟩
  · intro _ _ _ _ _ _ _ _ _ _ first rest _ projected
    cases projected with
    | cons head tail =>
      exact ⟨.cons (first head).1 (rest tail).1, fun _ => (first head).2⟩
  · intro _ _ _ _ _ _ _ ih _ projected
    cases projected with
    | cons _ tail => exact ih tail

/-- A journal global step updates its projected buffers by the FIFO action
of that step, including when anticipation discards alternatives. -/
theorem step_projects_queues {event : Action} {before after : Runtime}
    (moved : StepWith accepts event before after) {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) :
    ∃ next, Cfsm.QueueStep event.toCfsm queues next ∧ QueueProjection after next :=
  QueueProjection.step_of_channels (fun channel => step_projects_channel moved channel (projected channel))

theorem run_projects_queues {trace : List Action} {before after : Runtime}
    (run : Run (StepWith accepts) trace before after) {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) :
    ∃ next, Run Cfsm.QueueStep (trace.map Event.toCfsm) queues next ∧ QueueProjection after next :=
  QueueProjection.run_of_steps step_projects_queues run projected

/-- Every journal run from source syntax admits an exact queue projection
at its residual. -/
theorem initial_run_projects_queues {global : Scoped.Global (Fin n) Label SortName 0}
    {trace : List Action} {after : State (Fin n) Label SortName 0}
    (run : Run (StepWith accepts) trace (initial global) after) :
    ∃ next, Run Cfsm.QueueStep (trace.map Event.toCfsm) Cfsm.emptyQueues next ∧ QueueProjection after next :=
  run_projects_queues run (initial_projects_queues global)

end Mpst.Scoped.Async.Association
