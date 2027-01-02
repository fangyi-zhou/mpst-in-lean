import Mpst.Scoped.Async.Association.Projection.Labels
import Mpst.Scoped.Async.Association.Projection.Retained
import Mpst.Scoped.Async.Association.Variance.SubtypingTransport
import Mpst.Scoped.Graph.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative HalfSub Head Observe)
open Local.Async (SyncSubSubsort Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {accepts : List SortName → List SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "Action" => Event (Fin n) Label SortName

private theorem sends_bystander_head {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (otherSender : role ≠ message.sender) (otherReceiver : role ≠ message.receiver)
    (projected : Projects Tree.observes role (.branch (.ready (Global.channel message)) label sorts first rest)
      queue endpoint) :
    ∃ updatedType,
      Projects Tree.observes role (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
        queue updatedType ∧ HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible _ _ _ =>
    cases visible with
    | readySend sender => exact (otherSender sender).elim
    | readyReceive receiver => exact (otherReceiver receiver).elim
  | readyHidden sender receiver paired merged =>
    obtain ⟨child, inMenu, continuation⟩ := MenuMatches.chosen_at paired selected
    have member : child ∈ _ := List.mem_map_of_mem (f := Alternative.next) inMenu
    refine ⟨child, .of_head ?_ ?_ .branch (.pendingHidden sender receiver continuation),
      merged.lower member, merged.distinct_trees.2 child member⟩
    · intro inactive
      exact continuation.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact continuation.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)

/-- A send changes the projection of any role outside its channel only by
structural widening. Pending messages for that role are preserved modulo
cross-recipient queue commutation, even if an earlier send drops branches. -/
theorem Projects.send_bystander {role : Fin n} {event : Action} {before after : R}
    {queue : Q} {endpoint : T} (projected : Projects Tree.observes role before queue endpoint)
    (wellFormed : endpoint.DistinctLabels)
    (moved : StepWith accepts event before after) (sending : event.direction = .send)
    (otherSender : role ≠ event.communication.sender) (otherReceiver : role ≠ event.communication.receiver) :
    ∃ updatedType, Projects Tree.observes role after queue updatedType ∧
      HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels := by
  revert queue endpoint
  refine StepWith.rec
    (motive_1 := fun event before after _ => event.direction = .send →
      role ≠ event.communication.sender → role ≠ event.communication.receiver →
      ∀ {queue : Q} {endpoint : T}, Projects Tree.observes role before queue endpoint → endpoint.DistinctLabels →
        ∃ updatedType, Projects Tree.observes role after queue updatedType ∧
          HalfSub Tree.observes Tree.observes endpoint updatedType ∧ updatedType.DistinctLabels)
    (motive_2 := fun event canDiscard before after _ => event.direction = .send →
      role ≠ event.communication.sender → role ≠ event.communication.receiver →
      ∀ {queue : Q} {menu : List Alt},
        MenuMatches (fun next endpoint => Projects Tree.observes role next queue endpoint) menu before →
        (∀ alt ∈ menu, Tree.DistinctLabels alt.next) →
        RetainedProjections role queue menu after canDiscard)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved sending otherSender otherReceiver
  · intro _ _ _ _ _ _ _ _ selected _ _ sender receiver _ _ projected _
    exact sends_bystander_head selected sender receiver projected
  · intro _ _ impossible
    cases impossible
  · intro _ _ _ _ ih sending sender receiver _ _ projected deterministic
    exact ih sending sender receiver projected.unfold deterministic
  · intro _ _ _ _ _ _ _ _ _ _ ih sending sender receiver _ _ projected deterministic
    obtain ⟨_, _, _, exposed, view⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases view with
    | readyActive visible seen order paired =>
      have children := fun alt present => (deterministic.heads seen).2 alt (order.mem_iff.mpr present)
      exact RetainedProjections.visible visible seen order deterministic (fun _ => rfl)
        (ih sending sender receiver paired children)
    | readyHidden atSender atReceiver paired merged =>
      have children (alt : Alt) (present : alt ∈ _) : Tree.DistinctLabels alt.next :=
        merged.distinct_trees.2 alt.next (List.mem_map_of_mem present)
      exact RetainedProjections.hidden atSender atReceiver merged (ih sending sender receiver paired children)
  · intro _ _ _ _ _ _ _ _ _ _ same _ _ ih sending sender receiver _ _ projected deterministic
    obtain ⟨_, _, _, exposed, view⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases view with
    | readyActive visible seen order paired =>
      have children := fun alt present => (deterministic.heads seen).2 alt (order.mem_iff.mpr present)
      refine RetainedProjections.visible visible seen order deterministic ?_
        (ih sending sender receiver paired children)
      intro sends
      cases sends
      cases visible with
      | readySend participant => exact (sender (participant.trans same.symm)).elim
    | readyHidden atSender atReceiver paired merged =>
      have children (alt : Alt) (present : alt ∈ _) : Tree.DistinctLabels alt.next :=
        merged.distinct_trees.2 alt.next (List.mem_map_of_mem present)
      exact RetainedProjections.hidden atSender atReceiver merged (ih sending sender receiver paired children)
  · intro first nextFirst label sorts event channel _ _ ih sending sender receiver queue _ projected deterministic
    obtain ⟨_, _, _, exposed, view⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases view with
    | pendingSender atSender queued child =>
      obtain ⟨update, projects, compared, valid⟩ := ih sending sender receiver child deterministic
      refine ⟨update, .of_head ?_ ?_ .branch (.pendingSender atSender queued projects), compared, valid⟩
      · intro inactive
        rw [hasActingParticipant_pending] at inactive
        exact projects.heads.1 (Bool.or_eq_false_iff.mp inactive).2
      · intro impossible
        simp [hasQueuedSender_pending, atSender] at impossible
    | pendingReceiver atReceiver seen child =>
      have childValid := (deterministic.heads seen).2 _ List.mem_cons_self
      obtain ⟨update, projects, compared, valid⟩ := ih sending sender receiver child childValid
      let head : Head (Fin n) Label SortName T := .choice .receive channel.sender ⟨label, sorts, update⟩ []
      have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
      have notSender : role ≠ channel.sender := fun atSender => channel.distinct (atSender.symm.trans atReceiver)
      refine ⟨Tree.graft head, .of_head ?_ ?_ .branch (.pendingReceiver atReceiver shown projects),
        HalfSub.of_heads seen shown (.receive ?_), Tree.DistinctLabels.of_head shown (by simp [head, Head.alternatives]) ?_⟩
      · intro impossible
        simp [hasActingParticipant_pending, atReceiver] at impossible
      · intro empty
        exact projects.heads.2.1 (by simpa [hasQueuedSender_pending, notSender] using empty)
      · intro alt member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨_, List.mem_cons_self, rfl, rfl, compared⟩
      · intro alt member
        change alt ∈ [⟨label, sorts, update⟩] at member
        obtain rfl := List.mem_singleton.mp member
        exact valid
    | pendingHidden atSender atReceiver child =>
      obtain ⟨update, projects, compared, valid⟩ := ih sending sender receiver child deterministic
      refine ⟨update, .of_head ?_ ?_ .branch (.pendingHidden atSender atReceiver projects), compared, valid⟩
      · intro inactive
        exact projects.heads.1 (by simpa [hasActingParticipant_pending, atReceiver] using inactive)
      · intro empty
        exact projects.heads.2.1 (by simpa [hasQueuedSender_pending, atSender] using empty)
  · intro _ _ _ _ _ _ _ paired _
    cases paired
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ ihFirst ihRest sending sender receiver _ _ paired valid
    cases paired with
    | cons child children =>
      obtain ⟨new, projects, compared, wellFormed⟩ := ihFirst sending sender receiver child (valid _ List.mem_cons_self)
      obtain ⟨tail, subset, kept, restProjects, bounds⟩ := ihRest sending sender receiver children
        (fun alt present => valid alt (List.mem_cons_of_mem _ present))
      exact RetainedProjections.keep projects wellFormed compared ⟨tail, subset, kept, restProjects, bounds⟩
  · intro _ _ _ _ _ _ _ ih sending sender receiver _ _ paired valid
    cases paired with
    | cons _ children =>
      exact RetainedProjections.discard (ih sending sender receiver children
        (fun alt present => valid alt (List.mem_cons_of_mem _ present)))

/-- A role outside the communication channel stays associated after
matched sends. Its endpoint can keep its type after projection is widened. -/
theorem RoleAssociated.send_bystander
    {subsort : SortName → SortName → Prop} (reflexive : ∀ sort, subsort sort sort)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {role : Fin n} {event : Action} {global residual : R} {before after : TypingContext n Label SortName Endpoint}
    (associated : RoleAssociated subsort observe Tree.observes global before role)
    (validProjection : ∀ {queue endpoint}, Projects Tree.observes role global queue endpoint → endpoint.DistinctLabels)
    (moved : ContextStep subsort observe event.toCfsm before after)
    (globalStep : SubsortedStep subsort event global residual) (sending : event.direction = .send)
    (otherSender : role ≠ event.communication.sender) (otherReceiver : role ≠ event.communication.receiver) :
    RoleAssociated subsort observe Tree.observes residual after role := by
  obtain ⟨entry, queue, endpoint, atEntry, projected, queues, typed⟩ := associated
  obtain ⟨updatedType, afterProjection, widened, _⟩ :=
    projected.send_bystander (validProjection projected) globalStep sending otherSender otherReceiver
  have subject : event.toCfsm.subject = event.communication.sender := by simp [Event.subject, sending]
  have sameType := moved.unchanged role (fun same => otherSender (same.trans subject))
  have sameQueue : QueueCongruent (after.queues role) (before.queues role) := by
    simpa [Event.toCfsm, otherSender] using moved.send_queues_congr sending role
  cases final : after role with
  | none =>
    have sameDomain := moved.same_domain subsort observe role
    simp [atEntry, final] at sameDomain
  | some finalEntry =>
    have localType : finalEntry.2 = entry.2 := by
      simpa [TypingContext.endpoint, atEntry, final] using sameType
    have senderQueue : QueueCongruent finalEntry.1 entry.1 := by
      simpa [TypingContext.queues, atEntry, final] using sameQueue
    have widened := SyncSubSubsort.of_sync subsort reflexive widened.sync
    exact ⟨finalEntry, queue, updatedType, final, afterProjection, queues.congr subsort senderQueue .refl,
      localType.symm ▸ typed.transport_right subsort Tree.observes_functional transitive widened⟩

private theorem RoleAssociated.send_bystander_of_distinct
    {subsort : SortName → SortName → Prop} {Endpoint : Type}
    {observe : Observe (Fin n) Label SortName Endpoint}
    {event : Action} {global residual : R} {before after : TypingContext n Label SortName Endpoint}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {role : Fin n} (associated : RoleAssociated subsort observe Tree.observes global before role)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (moved : ContextStep subsort observe event.toCfsm before after)
    (globalStep : SubsortedStep subsort event global residual) (sending : event.direction = .send)
    (otherSender : role ≠ event.communication.sender) (otherReceiver : role ≠ event.communication.receiver) :
    RoleAssociated subsort observe Tree.observes residual after role :=
  associated.send_bystander reflexive transitive
    (fun projected => projected.distinct_labels (ListRelated.refl reflexive) distinct balanced)
    moved globalStep sending otherSender otherReceiver

/-- Every remaining role outside the send's channel stays associated. -/
theorem AssociatedContext.send_preserves_bystander
    {subsort : SortName → SortName → Prop} {Endpoint : Type}
    {observe : Observe (Fin n) Label SortName Endpoint}
    {event : Action} {global residual : R} {before after : TypingContext n Label SortName Endpoint}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (moved : ContextStep subsort observe event.toCfsm before after)
    (globalStep : SubsortedStep subsort event global residual) (sending : event.direction = .send)
    {role : Fin n} (otherSender : role ≠ event.communication.sender) (otherReceiver : role ≠ event.communication.receiver)
    (present : hasParticipant role residual = true) : RoleAssociated subsort observe Tree.observes residual after role := by
  have beforePresent : hasParticipant role global = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    cases (globalStep.preserves_absent role absent).symm.trans present
  exact (associated.associated role beforePresent).send_bystander_of_distinct reflexive transitive distinct balanced
    moved globalStep sending otherSender otherReceiver

/-- Retained entries for roles outside the send's channel and residual
protocol are idle. This includes roles dropped by an earlier choice. -/
theorem AssociatedContext.send_idle_bystander
    {subsort : SortName → SortName → Prop} {Endpoint : Type}
    {observe : Observe (Fin n) Label SortName Endpoint}
    {event : Action} {global residual : R} {before after : TypingContext n Label SortName Endpoint}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (moved : ContextStep subsort observe event.toCfsm before after)
    (globalStep : SubsortedStep subsort event global residual) (sending : event.direction = .send)
    {role : Fin n} (otherSender : role ≠ event.communication.sender) (otherReceiver : role ≠ event.communication.receiver)
    (absent : hasParticipant role residual = false) {entry : ContextEntry n Label SortName Endpoint}
    (found : after role = some entry) (prunable : ∃ tree, Local.Async.Prunes .send observe entry.2 tree) :
    entry.1 = [] ∧ observe entry.2 .end := by
  by_cases present : hasParticipant role global = true
  · exact ((associated.associated role present).send_bystander_of_distinct reflexive transitive distinct balanced
      moved globalStep sending otherSender otherReceiver).idle_of_absent absent found prunable
  · have subject : event.toCfsm.subject = event.communication.sender := by simp [Event.subject, sending]
    have sameType := moved.unchanged role (fun same => otherSender (same.trans subject))
    have sameQueue : QueueCongruent (after.queues role) (before.queues role) := by
      simpa [Event.toCfsm, otherSender] using moved.send_queues_congr sending role
    cases original : before role with
    | none =>
      have sameDomain := moved.same_domain subsort observe role
      simp [original, found] at sameDomain
    | some initial =>
      obtain ⟨empty, ended⟩ := associated.idleOutside role (Bool.eq_false_iff.mpr present) initial original
      have equalType : entry.2 = initial.2 := by simpa [TypingContext.endpoint, found, original] using sameType
      refine ⟨QueueCongruent.eq_nil ?_ rfl, equalType.symm ▸ ended⟩
      simpa [TypingContext.queues, original, found, empty] using sameQueue

end Mpst.Scoped.Async.Association
