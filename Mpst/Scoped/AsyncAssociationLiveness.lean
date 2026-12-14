import Mpst.Scoped.AsyncAssociationHeadProgress

namespace Mpst.Scoped.Async.Association

open Local (Observe)
open Local.Async (Tree)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Msg" => Label × List SortName

variable [DecidableEq Label]
variable {localRun : Cfsm.Execution (ContextStep subsort observe)}
variable {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}

/-- If all cuts retain structural association, fairness consumes the
initially queued label on its channel. Each completed global head on
another channel strictly reduces the depth of the waiting message. -/
theorem ExecutionCorrespondence.fair_consumes_queued_head
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (structural : ∀ i, StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states i) (localRun.states i))
    {start : Nat} {channel : Cfsm.Channel n} {label : Label} {sorts : List SortName} {rest : List Msg}
    (queued : (localRun.states start).queues.fifos channel = (label, sorts) :: rest) :
    ∃ i, start ≤ i ∧ ∃ accepted : List SortName,
      localRun.events i = some ⟨.receive, channel, label, accepted⟩ := by
  classical
  apply Classical.byContradiction
  intro never
  have noGlobal : ∀ i, start ≤ i → ∀ message,
      globalRun.events i ≠ some ⟨.receive, channel, message⟩ := by
    intro i waited message received
    obtain ⟨j, fromStart, _, accepted, took⟩ := replay.receive_head_of_later_receive queued waited received
    exact never ⟨j, fromStart, accepted, took⟩
  have noLocal : ∀ i, start ≤ i →
      ∀ action, localRun.events i = some action → action.direction = .receive → action.channel ≠ channel := by
    intro i waited action emitted direction same
    obtain ⟨⟨dir, peer, message⟩, fired, related⟩ := replay.global_event emitted
    have receives : dir = .receive := related.1.symm.trans direction
    have onChannel : peer = channel := related.2.1.symm.trans same
    subst dir
    subst peer
    exact noGlobal i waited _ fired
  let tracked := scopedChannel channel
  obtain ⟨bound, initially⟩ := replay.message_depth_of_queued queued
  let atDepth amount := ∃ i, start ≤ i ∧ messageDepth tracked (globalRun.states i) = some amount
  obtain ⟨least, _, _, ⟨cut, fromStart, depthAtCut⟩, minimal⟩ :=
    Cfsm.exists_first_index (start := 0) (bound := bound) (holds := atDepth) ⟨bound, by omega, by omega, start, by omega, initially⟩
  have projectedHead : ∃ head rest, replay.queues start channel = head :: rest := by
    have comparison := (replay.associated start).fifo_subtype (replay.projected start) channel
    rw [queued] at comparison
    generalize contents : replay.queues start channel = messages at comparison
    cases comparison
    exact ⟨_, _, rfl⟩
  obtain ⟨head, _, projectedQueued⟩ := projectedHead
  obtain ⟨_, stillQueued⟩ := replay.withFifos.retain_head_through Prod.snd
    (fun step => step.2) projectedQueued fromStart (fun i waited _ => noGlobal i waited)
  have nonempty : replay.queues cut channel ≠ [] := by
    change replay.queues cut channel = _ at stillQueued
    simp [stillQueued]
  have sender := hasQueuedSender_of_projected_fifo (replay.projected cut channel) nonempty
  have present := (hasParticipant_split channel.sender (globalRun.states cut)).trans
    (Bool.or_eq_true_iff.mpr (.inr sender))
  obtain ⟨i, waited, receivedChannel, receivedLabel, receivedSorts, emitted, removed⟩ :=
    replay.fair_head_completed fair (transitive := transitive) structural present
  have other : tracked ≠ receivedChannel := by
    intro same
    have sameFifo : channel = fifoChannel receivedChannel := congrArg fifoChannel same
    exact noGlobal i (Nat.le_trans fromStart waited) (receivedLabel, receivedSorts) (sameFifo.symm ▸ emitted)
  obtain ⟨atReceive, beforeReceive, leLeast⟩ := replay.message_depth_segment channel waited
    (fun k fromCut _ => noLocal k (Nat.le_trans fromStart fromCut)) _ depthAtCut
  obtain ⟨atPending, pendingDepth, leAtReceive⟩ :=
    messageDepth_exposes tracked removed _ beforeReceive
  obtain ⟨smaller, laterDepth, decreased⟩ := messageDepth_pending_child other pendingDepth
  exact minimal smaller (Nat.zero_le _) (by omega) ⟨i + 1, by omega, laterDepth⟩

end Mpst.Scoped.Async.Association
