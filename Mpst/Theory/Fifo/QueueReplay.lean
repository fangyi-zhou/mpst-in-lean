import Mpst.Theory.Fifo.Trace
import Mpst.Theory.Fifo.Diamond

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

private theorem channelTrace_of_untouched (channel : Channel n) (trace : List Fifo)
    (untouched : ∀ event ∈ trace, event.channel ≠ channel) : channelTrace channel trace = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro event present
  obtain ⟨actual, member, selected⟩ := List.mem_filterMap.mp present
  simp [untouched actual member] at selected

private theorem channelTrace_sends {channel : Channel n} {trace : List Fifo}
    (noReceive : ∀ event ∈ trace, event.direction = .receive → event.channel ≠ channel) :
    ∀ event ∈ channelTrace channel trace, event.direction = .send := by
  intro event member
  obtain ⟨raw, present, selected⟩ := List.mem_filterMap.mp member
  have same : raw.channel = channel ∧ raw = event := by simpa using selected
  obtain ⟨onChannel, rfl⟩ := same
  cases direction : raw.direction
  · rfl
  · exact (noReceive raw present direction onChannel).elim

private theorem QueueAction.drop_head_across_sends {message : Message} {source target : List Message}
    {trace : List Fifo} (run : Run QueueAction trace (message :: source) target)
    (sends : ∀ event ∈ trace, event.direction = .send) :
    ∃ residual, target = message :: residual ∧ Run QueueAction trace source residual := by
  generalize initial : message :: source = first at run
  induction run generalizing source with
  | empty => exact ⟨source, initial.symm, .empty⟩
  | @cons event before middle after rest move _ ih =>
    have sending := sends event List.mem_cons_self
    have queued : middle = message :: (source ++ [event.message]) := by
      unfold QueueAction at move
      rw [sending, ← initial, List.cons_append] at move
      exact move
    obtain ⟨residual, same, keeps⟩ :=
      ih (fun event member => sends event (List.mem_cons_of_mem _ member)) queued.symm
    have enqueue : QueueAction event source (source ++ [event.message]) := by
      simp [QueueAction, sending]
    exact ⟨residual, same, .cons enqueue keeps⟩

/-- Remove the first complete send/receive pair on a channel that starts
empty. Later sends can occur between the pair; they keep their order and
the residual run has the same final queues. -/
theorem QueueStep.cancel_first_message {channel : Channel n} {message : Message}
    {front middle rest : List Fifo} {before after : Buffers}
    (run : Run QueueStep (front ++ ⟨.send, channel, message⟩ :: (middle ++ ⟨.receive, channel, message⟩ :: rest))
      before after)
    (empty : before channel = [])
    (untouched : ∀ event ∈ front, event.channel ≠ channel)
    (noEarlierReceive : ∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel) :
    Run QueueStep (front ++ middle ++ rest) before after := by
  apply queue_run_of_channel_runs
  intro key
  by_cases tracked : key = channel
  · subst key
    have clearFront := channelTrace_of_untouched channel front untouched
    have original := channel_run run channel
    have unfolding : ∀ left right : List Fifo, channelTrace channel (left ++ right) =
        channelTrace channel left ++ channelTrace channel right := fun _ _ => List.filterMap_append
    have matching : channelTrace channel (front ++ middle ++ rest) =
        channelTrace channel middle ++ channelTrace channel rest := by
      rw [unfolding, unfolding, clearFront, List.nil_append]
    rw [matching, empty]
    rw [unfolding, clearFront, List.nil_append] at original
    simp only [channelTrace, List.filterMap_cons, ite_true, List.filterMap_append] at original
    change Run QueueAction (⟨.send, channel, message⟩ ::
      (channelTrace channel middle ++ ⟨.receive, channel, message⟩ :: channelTrace channel rest))
      (before channel) (after channel) at original
    rw [empty] at original
    cases original with
    | @cons _ _ queued _ _ send remainder =>
      have fills : queued = [message] := send
      obtain ⟨cut, intervening, receives⟩ := remainder.split_append (channelTrace channel middle)
      rw [fills] at intervening
      obtain ⟨residual, remains, shorter⟩ := QueueAction.drop_head_across_sends intervening (channelTrace_sends noEarlierReceive)
      cases receives with
      | @cons _ _ next _ _ consume tail =>
        have removes : cut = message :: next := consume
        rw [remains] at removes
        exact shorter.append ((List.cons.inj removes).2.symm ▸ tail)
  · have old := channel_run run key
    simpa only [channelTrace, List.filterMap_append, List.filterMap_cons, ite_eq_right (Ne.symm tracked),
      List.append_assoc] using old

private theorem QueueStep.first_message_pair_of_used {channel : Channel n} {trace : List Fifo} {before after : Buffers}
    (run : Run QueueStep trace before after) (startsEmpty : before channel = []) (completes : after channel = [] ∨ ∃ message, (⟨.receive, channel, message⟩ : Fifo) ∈ trace)
    (active : ∃ event ∈ trace, event.channel = channel) :
    ∃ (front middle rest : List Fifo) (message : Message),
      trace = front ++ ⟨.send, channel, message⟩ :: (middle ++ ⟨.receive, channel, message⟩ :: rest) ∧
      (∀ event ∈ front, event.channel ≠ channel) ∧
      ∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel := by
  have used : channelTrace channel trace ≠ [] := by
    intro absent
    obtain ⟨event, member, same⟩ := active
    have appears : event ∈ channelTrace channel trace :=
      List.mem_filterMap.mpr ⟨event, member, by simp [same]⟩
    exact List.not_mem_nil (absent ▸ appears)
  cases events : channelTrace channel trace with
  | nil => exact (used events).elim
  | cons first later =>
    obtain ⟨front, selected, suffix, traceShape, outside, pick, suffixTrace⟩ := List.filterMap_eq_cons_iff.mp events
    have firstSelected : selected.channel = channel ∧ selected = first := by simpa using pick
    obtain ⟨onChannel, rfl⟩ := firstSelected
    have noChannel : ∀ event ∈ front, event.channel ≠ channel := by
      intro event member
      simpa using outside event member
    have localRun := channel_run run channel
    rw [events, startsEmpty] at localRun
    cases localRun with
    | @cons _ _ middle _ _ step remaining =>
      obtain ⟨direction, actual, message⟩ := selected
      change actual = channel at onChannel
      subst actual
      cases direction with
      | receive => cases step
      | send =>
        have single : middle = [message] := step
        rw [single, ← suffixTrace] at remaining
        have hasReceive : channelMessages .receive channel suffix ≠ [] := by
          intro absent
          have noReceive (event : Fifo) (member : event ∈ suffix) (reads : event.direction = .receive)
              (atChannel : event.channel = channel) : False := by
            have found : event.message ∈ channelMessages .receive channel suffix :=
              List.mem_filterMap.mpr ⟨event, member, by simp [reads, atChannel]⟩
            exact List.not_mem_nil (absent ▸ found)
          rcases completes with endsEmpty | ⟨received, present⟩
          · obtain ⟨_, remains, _⟩ :=
              QueueAction.drop_head_across_sends remaining (channelTrace_sends noReceive)
            rw [endsEmpty] at remains
            cases remains
          · rw [traceShape] at present
            rcases List.mem_append.mp present with before | later
            · exact noChannel _ before rfl
            · rcases List.mem_cons.mp later with directionEq | after
              · exact Direction.noConfusion (congrArg Event.direction directionEq)
              · exact noReceive _ after rfl rfl
        obtain ⟨payload, tail, reads⟩ := List.exists_cons_of_ne_nil hasReceive
        obtain ⟨between, received, rest, remainderShape, skips, selectedReceive, _⟩ :=
          List.filterMap_eq_cons_iff.mp reads
        have noReceive : ∀ event ∈ between, event.direction = .receive → event.channel ≠ channel := by
          intro event member direction
          simpa [direction] using skips event member
        obtain ⟨receiveDirection, receiveChannel, receiveMessage⟩ := received
        have fields : (receiveDirection = .receive ∧ receiveChannel = channel) ∧ receiveMessage = payload := by
          simpa using selectedReceive
        obtain ⟨⟨reading, onChannel⟩, signature⟩ := fields
        subst receiveDirection
        subst receiveChannel
        subst payload
        rw [remainderShape] at remaining
        simp only [List.filterMap_append, List.filterMap_cons, ite_true] at remaining
        change Run QueueAction
          (channelTrace channel between ++ ⟨.receive, channel, receiveMessage⟩ :: channelTrace channel rest)
          [message] (after channel) at remaining
        obtain ⟨cut, beforeReceive, continued⟩ := remaining.split_append (channelTrace channel between)
        obtain ⟨_, head, _⟩ := QueueAction.drop_head_across_sends beforeReceive (channelTrace_sends noReceive)
        cases continued with
        | @cons _ _ afterReceive _ _ receive _ =>
          have consumes : cut = receiveMessage :: afterReceive := receive
          have sameMessage : receiveMessage = message := (List.cons.inj (consumes.symm.trans head)).1
          subst receiveMessage
          exact ⟨front, between, rest, message, traceShape.trans (congrArg (fun tail =>
            front ++ ⟨.send, channel, message⟩ :: tail) remainderShape), noChannel, noReceive⟩

/-- A channel used by a finite run with empty initial and final queues
has a first send and a first receive of the same message. No earlier
event uses the channel, and only sends on it can intervene. -/
theorem QueueStep.first_message_pair {channel : Channel n} {trace : List Fifo} {before after : Buffers}
    (run : Run QueueStep trace before after) (startsEmpty : before channel = []) (endsEmpty : after channel = [])
    (active : ∃ event ∈ trace, event.channel = channel) :
    ∃ (front middle rest : List Fifo) (message : Message),
      trace = front ++ ⟨.send, channel, message⟩ :: (middle ++ ⟨.receive, channel, message⟩ :: rest) ∧
      (∀ event ∈ front, event.channel ≠ channel) ∧
      ∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel := by
  exact QueueStep.first_message_pair_of_used run startsEmpty (.inl endsEmpty) active

/-- A receive on an initially empty channel identifies its first complete
FIFO pair, even if other messages remain buffered afterward. -/
theorem QueueStep.first_message_pair_of_receive {channel : Channel n} {trace : List Fifo} {before after : Buffers}
    (run : Run QueueStep trace before after) (startsEmpty : before channel = [])
    {received : Message} (present : (⟨.receive, channel, received⟩ : Fifo) ∈ trace) :
    ∃ (front middle rest : List Fifo) (message : Message),
      trace = front ++ ⟨.send, channel, message⟩ :: (middle ++ ⟨.receive, channel, message⟩ :: rest) ∧
      (∀ event ∈ front, event.channel ≠ channel) ∧
      ∀ event ∈ middle, event.direction = .receive → event.channel ≠ channel :=
  QueueStep.first_message_pair_of_used run startsEmpty (.inr ⟨received, present⟩) ⟨_, present, rfl⟩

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
  · subst channel
    have absent := channelTrace_of_untouched event.channel segment untouched
    have appendTrace (first last : List Fifo) :
        channelTrace event.channel (first ++ last) = channelTrace event.channel first ++ channelTrace event.channel last :=
      List.filterMap_append
    have kept (rest : List Fifo) :
        channelTrace event.channel (event :: rest) = event :: channelTrace event.channel rest := by
      simp only [channelTrace, List.filterMap_cons, ite_true]
    change channelTrace event.channel (event :: (segment ++ suffix)) = channelTrace event.channel (segment ++ event :: suffix)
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
