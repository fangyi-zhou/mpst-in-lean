import Mpst.Scoped.AsyncAssociationCompleteness
import Mpst.Scoped.AsyncAssociationEnabled
import Mpst.Scoped.AsyncAssociationProjectionPeers

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (Action Prunes Tree)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Msg" => Label × List SortName
local notation "Fifos" => Cfsm.Queues n Msg

/-- A message at the head of a projected FIFO also has a corresponding
head in the associated context, with a covariant payload. -/
theorem AssociatedContext.queue_head_of_projection
    {global : R} {before : Context} {queues : Fifos} {channel : Cfsm.Channel n}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (fifo : QueueProjection global queues) (sender : hasParticipant channel.sender global = true)
    {label : Label} {sorts : List SortName} {rest : List Msg}
    (queued : queues channel = (label, sorts) :: rest) :
    ∃ actual remaining, (before channel.sender).isSome ∧
      before.queues.fifos channel = (label, actual) :: remaining ∧ PayloadSubsort subsort actual sorts := by
  obtain ⟨entry, projectedQueue, projectedType, present, projection, refined, _⟩ :=
    associated.associated channel.sender sender
  have compared := refined.messagesFor subsort channel.receiver
  rw [projection.agrees_on_channel (fifo channel), queued] at compared
  generalize shape : messagesFor channel.receiver entry.1 = contents at compared
  cases compared with
  | @cons first _ tail _ sortComparison _ =>
    have same := sortComparison.1
    have message : first = (label, first.2) := Prod.ext same rfl
    refine ⟨first.2, tail, by simp [present], ?_, sortComparison.2⟩
    change messagesFor channel.receiver (before.queues channel.sender) = _
    rw [show before.queues channel.sender = entry.1 by simp [TypingContext.queues, present], shape]
    exact congrArg (· :: tail) message

omit [DecidableEq Label] in
private theorem PendingFrontier.tip_kind {global tip : R} {entries : List (Communication (Fin n) Label SortName)}
    (leading : PendingFrontier global entries tip) :
    tip = .end ∨ ∃ channel label sorts first rest, tip = .branch (.ready channel) label sorts first rest := by
  induction leading with
  | «end» _ => exact .inl rfl
  | ready _ => exact .inr ⟨_, _, _, _, _, rfl⟩
  | pending _ ih => exact ih

/-- An enabled global type gives an enabled context action. At the end of
the leading pending prefix, a ready sender can send or consume an older
pending input. If the prefix ends at termination, a pending receiver can
consume an input from it. -/
theorem AssociatedContext.has_step
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global residual : R} {before : Context} {event : Event (Fin n) Label SortName} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (globalStep : SubsortedStep subsort event global residual)
    (balanced : BalancedWith (PayloadSubsort subsort) global) (fifo : QueueProjection global queues) :
    ∃ localEvent after, ContextStep subsort observe localEvent before after := by
  have projections (role : Fin n) (present : hasParticipant role global = true) :
      ∃ (queue : List (Fin n × Msg)) (type : T), Projects Tree.observes role global queue type := by
    obtain ⟨_, queue, type, _, projected, _⟩ := associated.associated role present
    exact ⟨queue, type, projected⟩
  obtain ⟨entries, tip, leading, notEmpty⟩ := PendingFrontier.exists_of_step globalStep fifo projections
  have select (role : Fin n) (participates : Participates role global)
      (tipHead : ∀ {queue endpoint}, Projects Tree.observes role tip queue endpoint →
        (Tree.observes endpoint .end ∧ pendingInputs role entries ≠ []) ∨
          ∃ peer first rest, Tree.observes endpoint (.choice .send peer first rest)) :
      ∃ localEvent after, ContextStep subsort observe localEvent before after := by
    have present : hasParticipant role global = true := by
      rw [hasParticipant_split, hasActingParticipant_of_participates participates]
      rfl
    obtain ⟨entry, _, projected, found, projection, _, typed⟩ := associated.associated role present
    have atEndpoint : before.endpoint role = some entry.2 := by simp [TypingContext.endpoint, found]
    have leftPrunable := Prunes.exists_of_progress progress .send (initial atEndpoint)
    have treeProgress (tree : T) (_ : True) :
        ∃ head, Tree.observes tree head ∧ ∀ alt ∈ head.alternatives, True :=
      ⟨tree.head, rfl, fun _ _ => trivial⟩
    obtain ⟨right, rightPrunes⟩ := Prunes.exists_of_progress treeProgress .receive (state := projected) trivial
    obtain ⟨_, _, inputs, atTip⟩ := leading.projects_inputs projection
    obtain ⟨⟨direction, peer, label, sorts⟩, next, action, enabled⟩ :=
      inputs.subtype_initial_action Tree.observes_functional typed leftPrunable rightPrunes (tipHead atTip)
    cases direction with
    | send =>
      have different := typed.observed_peer_ne functional action
        (projection.avoids_self (ListRelated.refl reflexive) balanced) leftPrunable
      let channel : Cfsm.Channel n := ⟨role, peer, Ne.symm different⟩
      obtain ⟨after, stepped⟩ := ContextStep.send_of_endpoint (subsort := subsort) (channel := channel) atEndpoint action
      exact ⟨_, after, stepped⟩
    | receive =>
      rcases enabled with impossible | ⟨⟨direction, fromPeer, name, referenceSorts⟩, skipped, rest, shape, compared, legal⟩
      · cases impossible
      obtain ⟨sameDirection, samePeer, sameLabel, accepts⟩ := compared
      change Direction.receive = direction at sameDirection
      change peer = fromPeer at samePeer
      change label = name at sameLabel
      subst direction
      subst fromPeer
      subst name
      have earliest (act : Action (Fin n) Label SortName) (found : act ∈ skipped) : act.peer ≠ peer :=
        Ne.symm (legal act found).2
      obtain ⟨different, _, sender, available⟩ := leading.receive_fifo_head fifo shape earliest
      obtain ⟨actual, remaining, senderPresent, atHead, payload⟩ :=
        associated.queue_head_of_projection fifo sender available
      have accepted : PayloadSubsort subsort actual sorts := ListRelated.trans (related := subsort) transitive payload accepts
      obtain ⟨after, stepped⟩ := ContextStep.receive_of_endpoint atEndpoint action senderPresent accepted atHead
      exact ⟨_, after, stepped⟩
  rcases leading.tip_kind with ended | ⟨channel, label, sorts, first, rest, ready⟩
  · have somePending := notEmpty ended
    obtain ⟨pending, member⟩ := List.exists_mem_of_ne_nil entries somePending
    apply select pending.receiver (leading.receiver_participates member)
    intro queue endpoint atTip
    subst tip
    refine .inl ⟨atTip.heads.1 rfl, ?_⟩
    have included : (⟨.receive, pending.sender, pending.label, pending.payloads⟩ : Action (Fin n) Label SortName)
        ∈ pendingInputs pending.receiver entries :=
      List.mem_filterMap.mpr ⟨pending, member, by simp⟩
    rintro empty
    rw [empty] at included
    cases included
  · have acting : Participates channel.sender tip := ready.symm ▸ Participates.ready (.inl rfl)
    apply select channel.sender (leading.lift_tip_participant acting)
    intro queue endpoint atTip
    subst tip
    obtain ⟨_, _, _, exposed, root⟩ := atTip.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases root with
    | readyActive visible seen _ _ =>
      cases visible with
      | readySend _ => exact .inr ⟨_, _, _, seen⟩
      | readyReceive receiving => exact (channel.distinct receiving).elim
    | readyHidden sender _ _ _ => exact (sender rfl).elim

/-- Soundness of association in the journal's existential form. A global
step implies that the context can take a step matched by a compatible
global event. Their residuals remain associated. -/
theorem AssociatedContext.sound
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global residual : R} {before : Context} {event : Event (Fin n) Label SortName} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (globalStep : SubsortedStep subsort event global residual)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ localEvent after globalEvent next,
      ContextStep subsort observe localEvent before after ∧ SubsortedStep subsort globalEvent global next ∧
      EventSubtype subsort localEvent globalEvent.toCfsm ∧ AssociatedContext subsort observe Tree.observes next after := by
  have observeValid (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  obtain ⟨localEvent, after, localStep⟩ :=
    associated.has_step reflexive transitive functional observeValid initial globalStep balanced fifo
  obtain ⟨globalEvent, next, step, compared, associatedAfter⟩ :=
    associated.complete reflexive transitive functional progress initial localStep distinct balanced fifo
  exact ⟨localEvent, after, globalEvent, next, localStep, step, compared, associatedAfter⟩

end Mpst.Scoped.Async.Association
