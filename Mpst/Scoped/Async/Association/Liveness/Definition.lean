import Mpst.Scoped.Async.Association.StructuralPreservation

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (Tree)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Msg" => Label × List SortName

variable [DecidableEq Label]
variable {localRun : Cfsm.Execution (ContextStep subsort observe)}
variable {globalRun : Cfsm.Execution (GlobalFifoStep subsort)}

/-- The queued-message and waiting-input clauses of journal liveness.
A receive event records the accepted payload sort, so queued messages
are tracked by label on their FIFO. -/
structure ContextExecutionLive (run : Cfsm.Execution (ContextStep subsort observe)) : Prop where
  queued : ∀ i channel label sorts rest,
    (run.states i).queues.fifos channel = (label, sorts) :: rest →
    ∃ j, i ≤ j ∧ ∃ accepted : List SortName,
      run.events j = some ⟨.receive, channel, label, accepted⟩
  input : ∀ i (channel : Cfsm.Channel n) source first rest,
    (run.states i).endpoint channel.receiver = some source →
    observe source (.choice .receive channel.sender first rest) →
    ∃ j, i ≤ j ∧ ∃ message : Msg, run.events j = some ⟨.receive, channel, message⟩

/-- A context is live when every fair maximal execution from it
satisfies both liveness obligations. -/
def ContextLive (context : TypingContext n Label SortName Endpoint) : Prop :=
  ∀ run : Cfsm.Execution (ContextStep subsort observe), run.states 0 = context →
    run.Fair → ContextExecutionLive run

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

/-- If all cuts retain structural association, a fair execution
eventually serves every exposed input. Before the waiting role acts,
its endpoint stays fixed and each completed global head strictly
decreases the depth of that role. -/
theorem ExecutionCorrespondence.fair_serves_exposed_input
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional)
    (structural : ∀ i, StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states i) (localRun.states i))
    {start : Nat} {channel : Cfsm.Channel n} {source : Endpoint}
    {first : Local.Alternative Label SortName Endpoint} {rest : List (Local.Alternative Label SortName Endpoint)}
    (initial : (localRun.states start).endpoint channel.receiver = some source)
    (waiting : observe source (.choice .receive channel.sender first rest)) :
    ∃ i, start ≤ i ∧ ∃ message : Msg, localRun.events i = some ⟨.receive, channel, message⟩ := by
  classical
  apply Classical.byContradiction
  intro never
  let role := channel.receiver
  let acts i := ∃ event, localRun.events i = some event ∧ event.subject = role
  have endpointAt {stop : Nat} (waited : start ≤ stop)
      (silent : ∀ i, start ≤ i → i < stop → ¬ acts i) :
      (localRun.states stop).endpoint role = some source := by
    have same := localRun.component_eq_of_idle (fun state => state.endpoint role)
      (fun event => event.subject = role)
      (fun moved notActing => moved.unchanged role (Ne.symm notActing)) waited
      (fun i fromStart before event emitted same => silent i fromStart before ⟨event, emitted, same⟩)
    exact same.trans initial
  have noAction (i : Nat) (waited : start ≤ i) : ¬ acts i := by
    intro acted
    obtain ⟨j, fromStart, _, ⟨event, emitted, subject⟩, earlier⟩ :=
      Cfsm.exists_first_index (holds := acts) (bound := i) ⟨i, waited, Nat.le_refl _, acted⟩
    have atSource := endpointAt fromStart earlier
    obtain ⟨actual, next, present, _, head, seen, chosen⟩ := (Cfsm.Execution.event_step emitted).endpoints
    have sameSource := Option.some.inj (present.symm.trans (subject.symm ▸ atSource))
    subst actual
    rw [functional seen waiting] at chosen
    have key : event.direction = .receive ∧ Async.peer event = channel.sender := by
      generalize event.direction = direction at chosen ⊢
      generalize Async.peer event = peer at chosen ⊢
      cases chosen
      exact ⟨rfl, rfl⟩
    obtain ⟨direction, ⟨sender, receiver, distinct⟩, message⟩ := event
    obtain ⟨rfl, peer⟩ := key
    change sender = channel.sender at peer
    change receiver = channel.receiver at subject
    have sameChannel : (⟨sender, receiver, distinct⟩ : Cfsm.Channel n) = channel := by
      cases channel
      simp_all
    exact never ⟨j, fromStart, message, sameChannel ▸ emitted⟩
  have present (i : Nat) (waited : start ≤ i) : hasParticipant role (globalRun.states i) = true := by
    have endpoint := endpointAt waited (fun j fromStart _ => noAction j fromStart)
    by_cases active : hasParticipant role (globalRun.states i) = true
    · exact active
    · exfalso
      have absent := Bool.eq_false_iff.mpr active
      cases found : localRun.states i role with
      | none => simp [TypingContext.endpoint, found] at endpoint
      | some entry =>
        have same : entry.2 = source := by simpa [TypingContext.endpoint, found] using endpoint
        have ended := ((replay.associated i).idleOutside role absent entry found).2
        cases functional (same ▸ ended) waiting
  obtain ⟨bound, initially⟩ := (replay.balanced start) .empty role (present start (Nat.le_refl _))
  let atDepth amount := ∃ i, start ≤ i ∧ participantDepth role (globalRun.states i) = some amount
  obtain ⟨least, _, _, ⟨cut, fromStart, depthAtCut⟩, minimal⟩ :=
    Cfsm.exists_first_index (start := 0) (bound := bound) (holds := atDepth) ⟨bound, by omega, by omega, start, by omega, initially⟩
  obtain ⟨i, waited, receivedChannel, receivedLabel, receivedSorts, emitted, removed⟩ :=
    replay.fair_head_completed fair (transitive := transitive) structural (present cut fromStart)
  have noSubject {j : Nat} (waited : start ≤ j) {event : FifoEvent n Label SortName}
      (emitted : globalRun.events j = some event) : role ≠ event.subject := by
    intro equal
    obtain ⟨actual, fired, related⟩ := replay.local_event emitted
    exact noAction j waited ⟨actual, fired, (EventSubtype.subject_eq subsort related).trans equal.symm⟩
  have other : role ≠ receivedChannel.receiver := noSubject (Nat.le_trans fromStart waited) emitted
  let allowed (action : FifoEvent n Label SortName) := role ≠ action.subject
  have depthBounded := globalDepth_segment (participantDepth role) allowed
    (fun step different _ defined => participantDepth_step step different defined) waited
    (fun j sinceCut _ _ fired => noSubject (Nat.le_trans fromStart sinceCut) fired)
  obtain ⟨atReceive, beforeReceive, leLeast⟩ := depthBounded _ depthAtCut
  obtain ⟨atPending, pendingDepth, leAtReceive⟩ :=
    participantDepth_exposes role removed _ beforeReceive
  obtain ⟨smaller, laterDepth, decreased⟩ :=
    participantDepth_pending_child other (present (i + 1) (by omega)) pendingDepth
  exact minimal smaller (Nat.zero_le _) (by omega) ⟨i + 1, by omega, laterDepth⟩

/-- A fair execution satisfies both liveness clauses whenever its
global replay remains structurally associated. -/
theorem ExecutionCorrespondence.live_of_structural
    (replay : ExecutionCorrespondence subsort observe localRun globalRun) (fair : localRun.Fair)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional)
    (structural : ∀ i, StructurallyAssociated (subsort := subsort) (observe := observe)
      (globalRun.states i) (localRun.states i)) :
    ContextExecutionLive localRun :=
  ⟨fun _ _ _ _ _ queued => replay.fair_consumes_queued_head fair (transitive := transitive) structural queued,
    fun _ _ _ _ _ source waiting =>
      replay.fair_serves_exposed_input fair (transitive := transitive) functional structural source waiting⟩

/-- A balanced context below its projections by structural subtyping
is live. Each fair local run has a replay preserving that relation. -/
theorem StructurallyAssociated.context_live
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {context : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n Msg}
    (initial : ∀ {role source}, context.endpoint role = some source → valid source)
    (structural : StructurallyAssociated (subsort := subsort) (observe := observe) global context)
    (associated : AssociatedContext subsort observe Tree.observes global context)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projection : QueueProjection global queues) :
    ContextLive (subsort := subsort) (observe := observe) context := by
  intro run starts fair
  rw [← starts] at initial structural associated
  obtain ⟨globalRun, _, structuralAt, replay, _⟩ :=
    AssociatedContext.replay_execution_with reflexive transitive functional progress
      (StructurallyAssociated (subsort := subsort) (observe := observe))
      (fun ready associated structural moved distinct balanced fifo =>
        structural.complete reflexive transitive functional progress ready associated moved distinct balanced fifo)
      run initial associated distinct balanced projection structural
  exact replay.live_of_structural fair (transitive := transitive) functional structuralAt

end Mpst.Scoped.Async.Association
