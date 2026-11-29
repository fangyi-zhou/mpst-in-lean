import Mpst.Theory.FifoTrace

namespace Mpst.Cfsm

variable {n : Nat} {Message : Type}

local notation "Fifo" => Event n Message
local notation "Buffers" => Queues n Message

/-- The full event order on one channel, including both sends and receives. -/
def channelTrace (channel : Channel n) (trace : List Fifo) : List Fifo :=
  trace.filterMap fun event => if event.channel = channel then some event else none

private def QueueAction (event : Fifo) (before after : List Message) : Prop :=
  match event.direction with
  | .send => after = before ++ [event.message]
  | .receive => before = event.message :: after

private theorem channel_run {trace : List Fifo} {before after : Buffers}
    (run : Run QueueStep trace before after) (channel : Channel n) :
    Run QueueAction (channelTrace channel trace) (before channel) (after channel) := by
  induction run with
  | empty => exact .empty
  | @cons event source middle last rest moved _ ih =>
    by_cases active : event.channel = channel
    · subst channel
      simpa only [channelTrace, List.filterMap_cons, ite_true] using
        (Run.cons (step := QueueAction) (event := event) moved.1 ih)
    · have same := moved.2 channel (Ne.symm active)
      simpa only [channelTrace, List.filterMap_cons, ite_eq_right active, same] using ih

private theorem queue_run_of_channel_runs {trace : List Fifo} {before after : Buffers}
    (channels : ∀ channel, Run QueueAction (channelTrace channel trace) (before channel) (after channel)) :
    Run QueueStep trace before after := by
  induction trace generalizing before after with
  | nil =>
    have same : before = after := by
      funext channel
      have run := channels channel
      change Run QueueAction [] (before channel) (after channel) at run
      generalize after channel = result at run ⊢
      cases run
      rfl
    subst after
    exact .empty
  | cons event rest ih =>
    have active := channels event.channel
    simp only [channelTrace, List.filterMap_cons, ite_true] at active
    cases active with
    | @cons _ _ contents _ _ move tail =>
      let queued (channel : Channel n) :=
        if channel = event.channel then contents else before channel
      have advances : QueueStep event before queued := by
        refine ⟨?_, fun _ other => by simp only [queued, ite_eq_right other]⟩
        cases direction : event.direction <;> simpa only [queued, ite_true, direction, QueueAction] using move
      apply Run.cons advances (ih ?_)
      intro channel
      by_cases active : channel = event.channel
      · subst channel
        simpa only [queued, ite_true, channelTrace] using tail
      · simpa only [queued, ite_eq_right active, channelTrace, List.filterMap_cons, ite_eq_right (Ne.symm active)]
          using channels channel

/-- A different interleaving with the same send/receive sequence on each
channel has the same queue feasibility and final buffers. -/
theorem QueueStep.replay_of_channel_traces {trace replay : List Fifo} {before after : Buffers}
    (run : Run QueueStep trace before after)
    (same : ∀ channel, channelTrace channel replay = channelTrace channel trace) :
    Run QueueStep replay before after := by
  apply queue_run_of_channel_runs
  intro channel
  rw [same channel]
  exact channel_run run channel

/-- A queue action can cross any finite segment that leaves its channel
untouched. This applies even when the events have the same subject. -/
theorem QueueStep.move_earlier {segment suffix : List Fifo} {event : Fifo} {before after : Buffers}
    (run : Run QueueStep (segment ++ event :: suffix) before after)
    (untouched : ∀ other ∈ segment, other.channel ≠ event.channel) :
    Run QueueStep (event :: segment ++ suffix) before after := by
  apply QueueStep.replay_of_channel_traces run
  clear run
  intro channel
  by_cases tracked : event.channel = channel
  · have absent : channelTrace channel segment = [] := by
      subst channel
      induction segment with
      | nil => rfl
      | cons first rest ih =>
        simp only [channelTrace, List.filterMap_cons, ite_eq_right (untouched _ List.mem_cons_self)]
        exact ih (fun other appears => untouched other (List.mem_cons_of_mem _ appears))
    have appendTrace (first last : List Fifo) :
        channelTrace channel (first ++ last) = channelTrace channel first ++ channelTrace channel last :=
      List.filterMap_append
    have kept (rest : List Fifo) :
        channelTrace channel (event :: rest) = event :: channelTrace channel rest := by
      simp only [channelTrace, List.filterMap_cons, ite_eq_left tracked]
    change channelTrace channel (event :: (segment ++ suffix)) = channelTrace channel (segment ++ event :: suffix)
    rw [kept, appendTrace, appendTrace, kept, absent, List.nil_append, List.nil_append]
  · simp only [channelTrace, List.filterMap_cons, ite_eq_right tracked, List.filterMap_append]

end Mpst.Cfsm
