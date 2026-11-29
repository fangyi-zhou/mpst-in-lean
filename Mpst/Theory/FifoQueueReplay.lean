import Mpst.Theory.FifoTrace
import Mpst.Theory.FifoDiamond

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

private theorem QueueStep.swap_distinct {first second : Fifo} {before middle after : Buffers}
    (firstMove : QueueStep first before middle) (secondMove : QueueStep second middle after)
    (different : first.channel ≠ second.channel) :
    ∃ next, QueueStep second before next ∧ QueueStep first next after := by
  have original : Run QueueStep ([first] ++ second :: []) before after :=
      .cons firstMove (.cons secondMove .empty)
  have swapped := QueueStep.move_earlier original (fun event member => by
      obtain rfl := List.mem_singleton.mp member
      exact different)
  cases swapped with
  | cons send rest =>
    cases rest with
    | cons receive rest =>
      cases rest
      exact ⟨_, send, receive⟩

private theorem QueueStep.swap_receive_later {first second : Fifo} {before middle after : Buffers}
    (read : first.direction = .receive)
    (firstMove : QueueStep first before middle) (secondMove : QueueStep second middle after)
    (keepsOrder : second.direction = .receive → second.channel ≠ first.channel) :
    ∃ next, QueueStep second before next ∧ QueueStep first next after := by
  by_cases shared : second.channel = first.channel
  · have sends : second.direction = .send := by
      cases direction : second.direction with
      | send => rfl
      | receive => exact (keepsOrder direction shared).elim
    obtain ⟨sent, ready⟩ := QueueStep.exists_of_enabled second before (fun cannot => by rw [sends] at cannot; cases cannot)
    have different : first.subject ≠ second.subject := by
      simpa only [Event.subject, read, sends, shared] using first.channel.distinct.symm
    obtain ⟨last, fromRead, fromSend⟩ := firstMove.diamond ready different
    have same := fromRead.unique secondMove
    exact ⟨sent, ready, same ▸ fromSend⟩
  · exact firstMove.swap_distinct secondMove (Ne.symm shared)

/-- An enabled receive can be delayed across sends, including sends on its
own channel, and across receives on other channels. -/
theorem QueueStep.move_receive_later {segment suffix : List Fifo} {event : Fifo} {before after : Buffers}
    (read : event.direction = .receive)
    (run : Run QueueStep (event :: (segment ++ suffix)) before after)
    (keepsOrder : ∀ other ∈ segment, other.direction = .receive → other.channel ≠ event.channel) :
    Run QueueStep (segment ++ event :: suffix) before after := by
  induction segment generalizing before with
  | nil => exact run
  | cons first rest ih =>
    cases run with
    | cons receives remainder =>
      cases remainder with
      | cons moves tail =>
        obtain ⟨_, action, delayed⟩ := receives.swap_receive_later read moves (keepsOrder first List.mem_cons_self)
        exact .cons action (ih (.cons delayed tail)
          (fun other member => keepsOrder other (List.mem_cons_of_mem _ member)))

/-- Defer selected receives until after the suffix. Sends keep their relative
order and each channel's receive order is preserved. -/
theorem QueueStep.defer_receives {segment suffix : List Fifo} {before after : Buffers}
    (defer : Fifo → Bool) (run : Run QueueStep (segment ++ suffix) before after)
    (receives : ∀ event ∈ segment, defer event = true → event.direction = .receive)
    (keepsOrder : ∀ event ∈ segment, defer event = true →
      ∀ other ∈ segment.filter (fun action => !defer action) ++ suffix,
        other.direction = .receive → other.channel ≠ event.channel) :
    Run QueueStep (segment.filter (fun action => !defer action) ++ suffix ++ segment.filter defer) before after := by
  induction segment generalizing before with
  | nil => simpa using run
  | cons event rest ih =>
    cases run with
    | cons first remainder =>
      have stillInPrefix (other : Fifo)
          (member : other ∈ rest.filter (fun action => !defer action) ++ suffix) :
          other ∈ (event :: rest).filter (fun action => !defer action) ++ suffix := by
        rcases List.mem_append.mp member with kept | later
        · obtain ⟨present, retained⟩ := List.mem_filter.mp kept
          exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ present, retained⟩)
        · exact List.mem_append_right _ later
      have continues := ih remainder
        (fun other member => receives other (List.mem_cons_of_mem _ member))
        (fun other member chosen next present => keepsOrder other (List.mem_cons_of_mem _ member) chosen next
          (stillInPrefix next present))
      cases chosen : defer event with
      | false =>
        simpa only [List.filter_cons, chosen, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.cons_append] using
          Run.cons first continues
      | true =>
        have ordered (other : Fifo) (member : other ∈ rest.filter (fun action => !defer action) ++ suffix) :
            other.direction = .receive → other.channel ≠ event.channel := by
          apply keepsOrder event List.mem_cons_self chosen other
          simpa only [List.filter_cons, chosen, Bool.not_true, Bool.false_eq_true, ite_false] using member
        have lifted := QueueStep.move_receive_later (segment := rest.filter (fun action => !defer action) ++ suffix)
          (suffix := rest.filter defer) (receives event List.mem_cons_self chosen) (.cons first continues) ordered
        simpa only [List.filter_cons, chosen, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] using lifted

/-- An output can move ahead of already enabled receives, including
receives on its own channel, without changing the final queues. Earlier
sends to that channel retain their order. -/
theorem QueueStep.move_send_earlier {segment suffix : List Fifo} {event : Fifo} {before after : Buffers}
    (send : event.direction = .send)
    (run : Run QueueStep (segment ++ event :: suffix) before after)
    (keepsOrder : ∀ other ∈ segment, other.direction = .send → other.channel ≠ event.channel) :
    Run QueueStep (event :: (segment ++ suffix)) before after := by
  induction segment generalizing before with
  | nil => exact run
  | cons other rest ih =>
    cases run with
    | cons first restRun =>
      have movedEarlier := ih restRun (fun earlier member => keepsOrder earlier (List.mem_cons_of_mem _ member))
      cases movedEarlier with
      | @cons _ _ queued _ _ sendStep tail =>
        have swaps : ∃ next, QueueStep event before next ∧ QueueStep other next queued := by
          by_cases different : other.channel ≠ event.channel
          · exact first.swap_distinct sendStep different
          · have receive : other.direction = .receive := by
              cases direction : other.direction with
              | receive => rfl
              | send => exact (different (keepsOrder other List.mem_cons_self direction)).elim
            exact first.swap_receive_later receive sendStep (fun impossible => by simp [send] at impossible)
        obtain ⟨_, early, moved⟩ := swaps
        exact .cons early (.cons moved tail)

end Mpst.Cfsm
