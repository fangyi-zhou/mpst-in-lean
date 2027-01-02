import Mpst.Scoped.Async.Association.Execution
import Mpst.Theory.Fifo.Product

namespace Mpst.Scoped.Async.Association

open Local (Observe)
open Local.Async (Tree)
open OptionalDepth (DepthLe)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifo" => FifoEvent n Label SortName
local notation "Msg" => Label × List SortName
local notation "Fifos" => Cfsm.Queues n Msg

/-- Association gives a subsorting comparison on every FIFO. Absent
senders have empty local and projected queues. -/
theorem AssociatedContext.fifo_subtype {global : R} {context : Context} {queues : Fifos}
    (associated : AssociatedContext subsort observe Tree.observes global context)
    (projected : QueueProjection global queues) : QueueSubtype subsort context.queues.fifos queues := by
  intro channel
  by_cases present : hasParticipant channel.sender global = true
  · obtain ⟨entry, queue, tree, found, projection, subtype, _⟩ := associated.associated channel.sender present
    have related := subtype.messagesFor subsort channel.receiver
    rw [projection.agrees_on_channel (projected channel)] at related
    simpa [SenderQueues.fifos, TypingContext.queues, found] using related
  · have absent : hasParticipant channel.sender global = false := Bool.eq_false_iff.mpr present
    have noMessages : queues channel = [] := by
      apply Classical.byContradiction
      intro notEmpty
      have queued := hasQueuedSender_of_projected_fifo (projected channel) notEmpty
      exact Bool.noConfusion (queued.symm.trans (Bool.or_eq_false_iff.mp
        (hasParticipant_split channel.sender global ▸ absent)).2)
    have noLocal : context.queues channel.sender = [] := by
      cases found : context channel.sender with
      | none => simp [TypingContext.queues, found]
      | some entry =>
        have empty := (associated.idleOutside channel.sender absent entry found).1
        simp [TypingContext.queues, found, empty]
    simp only [SenderQueues.fifos, noLocal, noMessages, messagesFor, List.filterMap_nil]
    exact .nil

variable {localRun : Cfsm.Execution (ContextStep subsort observe)}
variable {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}

/-- View a FIFO channel in the scoped global syntax. -/
def scopedChannel (channel : Cfsm.Channel n) : Channel (Fin n) :=
  ⟨channel.sender, channel.receiver, channel.distinct⟩

/-- A message waiting in the context has a finite depth in the global
replay, as the projected FIFO contains a corresponding message. -/
theorem ExecutionCorrespondence.message_depth_of_queued
    (replay : ExecutionCorrespondence subsort observe localRun globalRun)
    {i : Nat} {channel : Cfsm.Channel n} {head : Msg} {rest : List Msg}
    (queued : (localRun.states i).queues.fifos channel = head :: rest) :
    ∃ bound, messageDepth (scopedChannel channel) (globalRun.states i) = some bound := by
  have comparison := (replay.associated i).fifo_subtype (replay.projected i) channel
  have sameLength := comparison.length_eq
  rw [queued, List.length_cons] at sameLength
  have counted := count_of_channelProjection (tracked := scopedChannel channel) (replay.projected i channel)
  exact messageDepth_of_positive_count _ _ (by omega) counted

omit [DecidableEq Label] in
/-- A rank that cannot increase at each step of an execution segment
cannot increase over the entire segment. -/
theorem globalDepth_segment (depth : R → Option Nat) (allowed : Fifo → Prop)
    (bounds : ∀ {action before after}, GlobalFifoStep subsort action before after →
      allowed action → DepthLe (depth after) (depth before))
    {start stop : Nat} (ordered : start ≤ stop)
    (events : ∀ i, start ≤ i → i < stop →
      ∀ action, globalRun.events i = some action → allowed action) :
    DepthLe (depth (globalRun.states stop)) (depth (globalRun.states start)) := by
  have remains (offset : Nat) (inside : start + offset ≤ stop) :
      DepthLe (depth (globalRun.states (start + offset))) (depth (globalRun.states start)) := by
    induction offset with
    | zero => exact DepthLe.refl _
    | succ offset ih =>
      have before : start + offset < stop := by omega
      have earlier := ih (Nat.le_of_lt before)
      have moves := globalRun.follows (start + offset)
      cases emitted : globalRun.events (start + offset) with
      | none =>
        rw [emitted] at moves
        exact moves.1.symm ▸ earlier
      | some action =>
        rw [emitted] at moves
        exact (bounds moves (events _ (Nat.le_add_right _ _) before action emitted)).trans earlier
  simpa only [Nat.add_sub_of_le ordered] using remains (stop - start) (by omega)

/-- The depth of a waiting message cannot grow during any segment of
the associated run that does not receive on its channel. -/
theorem ExecutionCorrespondence.message_depth_segment
    (replay : ExecutionCorrespondence subsort observe localRun globalRun)
    (channel : Cfsm.Channel n) {start stop : Nat} (ordered : start ≤ stop)
    (unreceived : ∀ i, start ≤ i → i < stop →
      ∀ action, localRun.events i = some action → action.direction = .receive → action.channel ≠ channel) :
    DepthLe (messageDepth (scopedChannel channel) (globalRun.states stop))
      (messageDepth (scopedChannel channel) (globalRun.states start)) := by
  let allowed (action : Fifo) := action.direction = .send ∨
    Global.channel (Event.ofCfsm action).communication ≠ scopedChannel channel
  apply globalDepth_segment (messageDepth (scopedChannel channel)) (allowed := allowed) (bounds := fun step permitted _ defined =>
    messageDepth_step step permitted defined) ordered
  intro i fromStart before action emitted
  cases direction : action.direction with
  | send => exact .inl direction
  | receive =>
    right
    intro same
    have onChannel : action.channel = channel := congrArg fifoChannel same
    obtain ⟨actual, fired, compared⟩ := replay.local_event emitted
    exact unreceived i fromStart before actual fired
      (compared.1.trans direction) (compared.2.1.trans onChannel)

/-- If the replay eventually receives on a queued channel, the local
execution receives the head label there, with its accepted payload. -/
theorem ExecutionCorrespondence.receive_head_of_later_receive
    (replay : ExecutionCorrespondence subsort observe localRun globalRun)
    {start later : Nat} {channel : Cfsm.Channel n} {label : Label} {payload : List SortName} {rest : List Msg}
    (queued : (localRun.states start).queues.fifos channel = (label, payload) :: rest)
    (ordered : start ≤ later) {message : Msg}
    (received : globalRun.events later = some ⟨.receive, channel, message⟩) :
    ∃ i, start ≤ i ∧ i ≤ later ∧ ∃ accepted : List SortName,
      localRun.events i = some ⟨.receive, channel, label, accepted⟩ := by
  have compare := (replay.associated start).fifo_subtype (replay.projected start) channel
  rw [queued] at compare
  generalize currently : replay.queues start channel = pending at compare
  cases compare with
  | @cons _ projected _ remainder comparison _ =>
    have name : projected.1 = label := comparison.1.symm
    have atHead : replay.queues start channel = projected :: remainder := currently
    obtain ⟨i, laterThanStart, beforeReceive, consumed⟩ := replay.withFifos.first_receive_head Prod.snd
      (fun step => step.2) atHead ordered received
    obtain ⟨⟨direction, actualChannel, actualLabel, actualSorts⟩, seen, sub⟩ := replay.local_event consumed
    exact ⟨i, laterThanStart, beforeReceive, actualSorts, by
      have sameDirection : direction = .receive := sub.1
      have sameChannel : actualChannel = channel := sub.2.1
      have sameLabel : actualLabel = label := sub.2.2.1.trans name
      simpa only [sameDirection, sameChannel, sameLabel] using seen⟩

end Mpst.Scoped.Async.Association
