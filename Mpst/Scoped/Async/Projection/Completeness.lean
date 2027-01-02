import Mpst.Scoped.Async.Projection.Soundness

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "GS" => Alternatives (Fin n) Label SortName 0
local notation "E" => Event (Fin n) Label SortName
local notation "L" => Endpoint n Label SortName

theorem Step.send_at {a : Communication (Fin n) Label SortName}
    {label : Label} {sorts : List SortName} {first next : G} {rest : GS} {index : Nat}
    (selected : At a.label a.payloads next index (.cons label sorts first rest)) :
    Step ⟨.send, a⟩ (.branch (.ready (Global.channel a)) label sorts first rest)
      (.branch (.pending (Global.channel a) index) label sorts first rest) := by
  cases selected with
  | here => exact .sendHead
  | there pos => exact .sendTail pos

theorem Step.receive_at {a : Communication (Fin n) Label SortName}
    {label : Label} {sorts : List SortName} {first next : G} {rest : GS} {index : Nat}
    (selected : At a.label a.payloads next index (.cons label sorts first rest)) :
    Step ⟨.receive, a⟩ (.branch (.pending (Global.channel a) index) label sorts first rest) next := by
  cases selected with
  | here => exact .receiveHead
  | there pos => exact .receiveTail pos

private theorem StepAt.of_at_step {event : E} {alternatives : GS} {index : Nat}
    {label : Label} {sorts : List SortName} {next after : G}
    (selected : At label sorts next index alternatives) (step : Step event next after) :
    ∃ residual, StepAt event index alternatives residual := by
  induction selected with
  | here => exact ⟨_, .here step⟩
  | there _ ih =>
    obtain ⟨_, moved⟩ := ih
    exact ⟨_, .there moved⟩

theorem Step.under_pending_at {event : E} {channel : Scoped.Channel (Fin n)}
    {label chosen : Label} {sorts payloads : List SortName} {first next after : G} {rest : GS} {index : Nat}
    (different : event.subject ≠ channel.receiver)
    (selected : At chosen payloads next index (.cons label sorts first rest)) (step : Step event next after) :
    ∃ residual, Step event (.branch (.pending channel index) label sorts first rest) residual := by
  cases selected with
  | here => exact ⟨_, .underPendingHead different step⟩
  | there pos =>
    obtain ⟨_, moved⟩ := StepAt.of_at_step pos step
    exact ⟨_, .underPendingTail different moved⟩

theorem StepAll.of_choices {event : E} {depth : Nat}
    {rest : Alternatives (Fin n) Label SortName depth}
    (moves : ∀ {label sorts next index}, At label sorts next index rest → ∃ after, Step event next after) :
    ∃ nextRest, StepAll event rest nextRest := by
  revert moves
  refine Branches.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ branches =>
      (∀ {label sorts next index}, At label sorts next index branches → ∃ after, Step event next after) →
        ∃ residual, StepAll event branches residual)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial) ?_ ?_ rest
  · intros
    exact ⟨_, .nil⟩
  · intro _ _ _ _ _ _ ih moves
    obtain ⟨_, head⟩ := moves .here
    obtain ⟨_, tail⟩ := ih (fun pos => moves (.there pos))
    exact ⟨_, .cons head tail⟩

private theorem channel_eq {left right : Scoped.Channel (Fin n)}
    (sender : left.sender = right.sender) (receiver : left.receiver = right.receiver) : left = right := by
  cases left
  cases right
  simp only at sender receiver
  subst_vars
  rfl

theorem send_channel {event : E} {channel : Scoped.Channel (Fin n)}
    (sending : event.direction = .send) (actor : event.subject = channel.sender)
    (other : peer event.toCfsm = channel.receiver) : Global.channel event.communication = channel := by
  apply channel_eq
  · simpa [Global.channel, Event.subject, sending] using actor
  · simpa [Global.channel, peer, Event.toCfsm, sending] using other

theorem receive_channel {event : E} {channel : Scoped.Channel (Fin n)}
    (receiving : event.direction = .receive) (actor : event.subject = channel.receiver)
    (other : peer event.toCfsm = channel.sender) : Global.channel event.communication = channel := by
  apply channel_eq
  · simpa [Global.channel, peer, Event.toCfsm, receiving] using other
  · simpa [Global.channel, Event.subject, receiving] using actor

def Receivable (event : E) (messages : List (Label × List SortName)) : Prop :=
  event.direction = .receive → ∃ tail, messages = event.toCfsm.message :: tail

theorem Configuration.step.receivable {event : E} {source next : Configuration n Label SortName}
    (moved : Configuration.step event.toCfsm source next) :
    Receivable event (source.queues event.toCfsm.channel) := by
  intro receiving
  refine ⟨next.queues event.toCfsm.channel, ?_⟩
  have direction : event.toCfsm.direction = .receive := receiving
  simpa only [direction] using moved.2.2.1

theorem ready_choice_projects_at {event : E} {channel : Scoped.Channel (Fin n)}
    {label chosen : Label} {sorts payloads : List SortName} {first next : G} {rest : GS} {index : Nat}
    {messages : List (Label × List SortName)}
    (queues : ChannelProjection event.toCfsm.channel (.branch (.ready channel) label sorts first rest) messages)
    (pos : At chosen payloads next index (.cons label sorts first rest)) :
    ChannelProjection event.toCfsm.channel next messages := by
  cases queues with
  | ready _ head tail => exact (AlternativesProjection.cons head tail).at pos

theorem ready_receive_blocked {event : E} {channel : Scoped.Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : G} {rest : GS} {messages : List (Label × List SortName)}
    (receiving : event.direction = .receive) (same : Global.channel event.communication = channel)
    (queues : ChannelProjection event.toCfsm.channel (.branch (.ready channel) label sorts first rest) messages)
    (receivable : Receivable event messages) : False := by
  have active : event.toCfsm.channel = fifoChannel (Global.channel event.communication) := rfl
  rw [same] at active
  cases queues with
  | ready empty _ _ =>
    obtain ⟨_, queued⟩ := receivable receiving
    rw [empty active] at queued
    cases queued

/-- The head of a nonempty FIFO fixes the receive at a pending interaction. -/
theorem pending_receive_of_fifo {event : E} {channel : Scoped.Channel (Fin n)} {index : Nat}
    {label : Label} {sorts : List SortName} {first : G} {rest : GS} {messages : List (Label × List SortName)}
    (receiving : event.direction = .receive) (same : Global.channel event.communication = channel)
    (queues : ChannelProjection event.toCfsm.channel (.branch (.pending channel index) label sorts first rest) messages)
    (receivable : Receivable event messages) :
    ∃ after, Step event (.branch (.pending channel index) label sorts first rest) after := by
  have active : event.toCfsm.channel = fifoChannel (Global.channel event.communication) := rfl
  rw [same] at active
  cases queues with
  | pending selected _ =>
    obtain ⟨_, queued⟩ := receivable receiving
    simp only [prependMessage, active, ite_eq_left] at queued
    have picked := (List.cons.inj queued).1
    change (_, _) = (event.communication.label, event.communication.payloads) at picked
    obtain ⟨labelEq, sortsEq⟩ := Prod.mk.inj picked
    rw [labelEq, sortsEq] at selected
    cases event with
    | mk direction a =>
      cases receiving
      rw [← same]
      exact ⟨_, Step.receive_at selected⟩

theorem pending_choice_projects_at {event : E} {channel : Scoped.Channel (Fin n)}
    {label chosen : Label} {sorts payloads : List SortName} {first next : G} {rest : GS} {index : Nat}
    {messages : List (Label × List SortName)}
    (different : event.subject ≠ channel.receiver)
    (selected : At chosen payloads next index (.cons label sorts first rest))
    (queues : ChannelProjection event.toCfsm.channel (.branch (.pending channel index) label sorts first rest) messages)
    (receivable : Receivable event messages) :
    ∃ tail, ChannelProjection event.toCfsm.channel next tail ∧ Receivable event tail := by
  cases queues with
  | pending buffered queue =>
    rename_i continuationMessages
    obtain ⟨rfl, rfl, rfl⟩ := At.unique selected buffered
    refine ⟨continuationMessages, queue, ?_⟩
    intro receiving
    have otherChannel : event.toCfsm.channel ≠ fifoChannel channel := by
      intro same
      have sameReceiver := congrArg Cfsm.Channel.receiver same
      exact different (by simpa [Event.subject, Event.toCfsm, fifoChannel, receiving] using sameReceiver)
    simpa [prependMessage, otherChannel] using receivable receiving

private theorem global_step_of_head {event : E} {before : G} {head next : L}
    {messages : List (Label × List SortName)}
    (projected : HeadProjection event.subject (Projects event.subject) before head)
    (move : Local.HeadStep event.direction (peer event.toCfsm) event.communication.label
      event.communication.payloads head next)
    (queues : ChannelProjection event.toCfsm.channel before messages)
    (receivable : Receivable event messages) :
    ∃ after, Step event before after := by
  induction projected generalizing messages with
  | absent => cases move
  | unfold _ ih =>
    cases queues with
    | mu original =>
      have beforeUnfolded := initial_unfold original ▸ initial_projects_channel event.toCfsm.channel original.unfold
      obtain ⟨_, moved⟩ := ih move beforeUnfolded receivable
      exact ⟨_, .unfold moved⟩
  | readySend actor _ alternatives =>
    obtain ⟨sending, other, choice⟩ := move.choice_of_branch
    obtain ⟨index, _, selected, _⟩ := alternatives.selects choice
    have same := send_channel sending actor other
    cases event with
    | mk direction a =>
      cases sending
      rw [← same]
      exact ⟨_, Step.send_at selected⟩
  | readyReceive actor _ _ =>
    obtain ⟨receiving, other, _⟩ := move.choice_of_branch
    exact (ready_receive_blocked receiving (receive_channel receiving actor other) queues receivable).elim
  | readyHidden sender receiver _ ih =>
    obtain ⟨nextFirst, first⟩ := ih .here move (ready_choice_projects_at queues .here) receivable
    obtain ⟨nextRest, rest⟩ := StepAll.of_choices (fun pos =>
      ih (.there pos) move (ready_choice_projects_at queues (.there pos)) receivable)
    exact ⟨_, .underReady sender receiver first rest⟩
  | pendingReceive actor _ _ =>
    obtain ⟨receiving, other, _⟩ := move.choice_of_branch
    exact pending_receive_of_fifo receiving (receive_channel receiving actor other) queues receivable
  | pendingHidden different selected evidence ih =>
    obtain ⟨_, inside, readyInside⟩ := pending_choice_projects_at different selected queues receivable
    obtain ⟨_, moved⟩ := ih move inside readyInside
    exact Step.under_pending_at different selected moved

/-- Every step of related projected endpoints and queues is matched by a
global step, with the given local residual related to the global residual. -/
theorem local_step_to_global {event : E} {before : G} {source next : Configuration n Label SortName}
    (aligned : ProjectsConfiguration before source) (moved : Configuration.step event.toCfsm source next) :
    ∃ after, Step event before after ∧ ProjectsConfiguration after next := by
  obtain ⟨head, exposed, headProject⟩ := (aligned.1 event.subject).exposes
  have move : EndpointStep event.toCfsm (source.endpoints event.subject) (next.endpoints event.subject) := moved.1
  have headStep := exposed.step_iff.mp move
  obtain ⟨after, step⟩ := global_step_of_head headProject headStep (aligned.2 _) moved.receivable
  obtain ⟨other, simulated, alignedAfter⟩ := global_step_to_local aligned step
  have same := Configuration.step_unique_of (aligned.1 event.subject).deterministic simulated moved
  exact ⟨after, step, same ▸ alignedAfter⟩

theorem local_run_to_global {trace : List (FifoEvent n Label SortName)}
    {global : G} {source next : Configuration n Label SortName}
    (aligned : ProjectsConfiguration global source) (run : Run Configuration.step trace source next) :
    ∃ after, Run Step (trace.map Event.ofCfsm) global after ∧ ProjectsConfiguration after next := by
  induction run generalizing global with
  | empty => exact ⟨global, .empty, aligned⟩
  | cons moved _ ih =>
    obtain ⟨middle, head, midProjection⟩ :=
      local_step_to_global (event := Event.ofCfsm _) aligned (by simpa using moved)
    obtain ⟨after, rest, endProjection⟩ := ih midProjection
    exact ⟨after, .cons head rest, endProjection⟩

/-- Relative to runtime projection, asynchronous global reduction and the
local FIFO product admit exactly the same finite observable prefixes. -/
theorem global_local_traces_iff {global : G} {source : Configuration n Label SortName} {trace : List E}
    (aligned : ProjectsConfiguration global source) :
    (∃ after, Run Step trace global after) ↔ Configuration.traces source (trace.map Event.toCfsm) := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨next, moved, _⟩ := global_run_to_local aligned run
    exact ⟨next, moved⟩
  · rintro ⟨_, run⟩
    obtain ⟨after, moved, _⟩ := local_run_to_global aligned run
    exact ⟨after, by simpa [List.map_map, Function.comp_def] using moved⟩

end Mpst.Scoped.Async
