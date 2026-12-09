import Mpst.Scoped.AsyncAssociationReceiveProjection
import Mpst.Scoped.AsyncAssociationSend
import Mpst.Scoped.AsyncAssociationSendContext
import Mpst.Scoped.AsyncAssociationSubtypingTransport
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Observe SyncSub)
open Local.Async (AsyncSubSubsort Prunes SendContext SyncSubSubsort SyncSubsortHead Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "B" => Alternatives (Fin n) Label SortName 0

omit [DecidableEq Label] in
private theorem tree_sync_refl (reflexive : ∀ sort, subsort sort sort) (tree : T) :
    SyncSubSubsort subsort Tree.observes Tree.observes tree tree :=
  SyncSubSubsort.of_sync subsort reflexive
    (SyncSub.refl (invariant := fun _ => True) (fun state _ => ⟨state.head, rfl, fun _ _ => trivial⟩) trivial)

/-- A send that selects the head branch widens the projection of each
nonsender structurally and leaves its sender queue unchanged. At the
receiver the selected input uses the actual payload of the pending message. -/
theorem Projects.send_head_other (reflexive : ∀ sort, subsort sort sort)
    {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (other : role ≠ message.sender)
    (projected : Projects Tree.observes role (.branch (.ready (Global.channel message)) label sorts first rest)
      queue endpoint) :
    ∃ updated, Projects Tree.observes role
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) queue updated ∧
      SyncSubSubsort subsort Tree.observes Tree.observes endpoint updated := by
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible observed order paired =>
    cases visible with
    | readySend sender => exact (other sender).elim
    | readyReceive receiver =>
      obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
      have offered := order.mem_iff.mpr inMenu
      let head : Local.Head (Fin n) Label SortName T :=
        .choice .receive message.sender ⟨message.label, message.payloads, child⟩ []
      let updated := Tree.graft head
      refine ⟨updated, .of_head ?_ ?_ .branch (.pendingReceiver receiver (Tree.head_graft head) childProjection),
        SyncSubSubsort.of_heads subsort observed (Tree.head_graft head) ?_⟩
      · intro impossible
        simp [hasActingParticipant_pending, receiver] at impossible
      · intro empty
        exact childProjection.heads.2.1 (by simpa [hasQueuedSender_pending, other, Global.channel] using empty)
      · apply SyncSubsortHead.receive
        intro alt present
        have same : alt = ⟨message.label, message.payloads, child⟩ := List.mem_singleton.mp present
        cases same
        exact ⟨_, offered, rfl, payload, tree_sync_refl reflexive child⟩
  | readyHidden sender receiver paired merged =>
    obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
    refine ⟨child, .of_head ?_ ?_ .branch (.pendingHidden sender receiver childProjection),
      SyncSubSubsort.of_sync subsort reflexive (merged.lower ?_).sync⟩
    · intro inactive
      exact childProjection.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
    · intro empty
      exact childProjection.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
    · exact List.mem_map_of_mem inMenu

/-- When the global send selects its head choice, every previously
associated nonsender has an associated entry afterward. -/
theorem RoleAssociated.send_head_other
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName} {role : Fin n}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (other : role ≠ message.sender)
    (associated : RoleAssociated subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before role)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after) :
    RoleAssociated subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after role := by
  obtain ⟨entry, queue, endpoint, atEntry, projected, queues, typed⟩ := associated
  obtain ⟨updated, afterProjection, widened⟩ := projected.send_head_other reflexive selected payload other
  have sameType := moved.unchanged role other
  have sameQueue : QueueCongruent (after.queues role) (before.queues role) := by
    simpa [Event.toCfsm, other] using moved.send_queues_congr rfl role
  cases final : after role with
  | none =>
    have sameDomain := moved.same_domain subsort observe role
    simp [atEntry, final] at sameDomain
  | some finalEntry =>
    have localType : finalEntry.2 = entry.2 := by
      simpa [TypingContext.endpoint, atEntry, final] using sameType
    have senderQueue : QueueCongruent finalEntry.1 entry.1 := by
      simpa [TypingContext.queues, atEntry, final] using sameQueue
    exact ⟨finalEntry, queue, updated, final, afterProjection, queues.congr subsort senderQueue .refl,
      localType.symm ▸ typed.transport_right subsort Tree.observes_functional transitive widened⟩

/-- Project a send at the global head onto its sender. The projection
records the actual payload, and the local continuation removes the
selected send. The recipient FIFO was empty at the ready interaction. -/
theorem Projects.send_head_sender
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {queue : Q} {endpoint : T}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (projected : Projects Tree.observes message.sender
      (.branch (.ready (Global.channel message)) label sorts first rest) queue endpoint)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    ∃ updated, Projects Tree.observes message.sender
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
      (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      SendContext subsort Tree.observes message.receiver message.label message.payloads endpoint updated := by
  have empty := projected.agrees_on_channel fifo
  have readyEmpty : messages = [] := by
    cases fifo with
    | ready empty _ _ => exact empty rfl
  rw [readyEmpty] at empty
  obtain ⟨_, _, _, exposed, view⟩ := projected.heads
  obtain rfl := exposed.unique Term.Exposes.branch
  cases view with
  | readyActive visible observed order paired =>
    cases visible with
    | readyReceive receiver => exact (message.distinct receiver).elim
    | readySend _ =>
      obtain ⟨child, inMenu, childProjection⟩ := MenuMatches.chosen_at paired selected
      have offered := order.mem_iff.mpr inMenu
      have labels := (order.map Alternative.label).nodup_iff.mpr (show _ from
        paired.labels.symm ▸ of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp distinct).1).1)
      refine ⟨child, .of_head ?_ ?_ .branch
        (.pendingSender rfl (append_eq_cons_of_empty_fifo empty) childProjection),
        .send observed labels offered rfl payload⟩
      · intro inactive
        exact childProjection.heads.1 (by simpa [hasActingParticipant_pending, Global.channel, message.distinct] using inactive)
      · intro impossible
        simp [hasQueuedSender_pending, Global.channel] at impossible
  | readyHidden sender _ _ _ => exact (sender rfl).elim

private theorem RoleAssociated.send_head_sender
    (reflexive : ∀ sort, subsort sort sort)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (associated : RoleAssociated subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before message.sender)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    RoleAssociated subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after message.sender := by
  obtain ⟨entry, queue, endpoint, atEntry, projected, queues, typed⟩ := associated
  obtain ⟨updated, afterProjection, cut⟩ := projected.send_head_sender selected payload distinct fifo
  obtain ⟨source, continuation, atSource, atNext, sends⟩ := moved.endpoints
  change before.endpoint message.sender = some source at atSource
  change after.endpoint message.sender = some continuation at atNext
  have current : source = entry.2 := by simpa [TypingContext.endpoint, atEntry] using atSource.symm
  subst source
  have refined := cut.residual_subtype subsort Tree.observes message.receiver message.label message.payloads
    Tree.observes_functional (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
    typed sends trivial
  cases final : after message.sender with
  | none => simp [TypingContext.endpoint, final] at atNext
  | some finalEntry =>
    have localType : finalEntry.2 = continuation := by
      simpa [TypingContext.endpoint, final] using atNext
    have sameQueue := moved.send_queues_congr rfl message.sender
    have senderQueue : QueueCongruent finalEntry.1 (entry.1 ++ [(message.receiver, (message.label, message.payloads))]) := by
      simpa [TypingContext.queues, Event.toCfsm, atEntry, final] using sameQueue
    exact ⟨finalEntry, _, updated, final, afterProjection,
      (queues.snoc subsort _ reflexive).congr subsort senderQueue .refl, localType.symm ▸ refined⟩

/-- The associated context is preserved when both sends select a branch
of the global head. This includes entries for roles which have departed. -/
theorem AssociatedContext.send_head_preserves
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    {message : Communication (Fin n) Label SortName}
    {label : Label} {sorts declared : List SortName} {first next : R} {rest : B} {index : Nat}
    {before after : TypingContext n Label SortName Endpoint}
    (selected : At message.label declared next index (.cons label sorts first rest))
    (payload : PayloadSubsort subsort message.payloads declared)
    (associated : AssociatedContext subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree) :
    AssociatedContext subsort observe Tree.observes
      (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after := by
  have globalStep := StepWith.send (accepts := PayloadSubsort subsort) selected payload
  have preserves {role : Fin n} (present : hasParticipant role
        (.branch (.ready (Global.channel message)) label sorts first rest) = true) :
      RoleAssociated subsort observe Tree.observes
        (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) after role := by
    by_cases sender : role = message.sender
    · subst role
      exact (associated.associated _ present).send_head_sender reflexive selected payload moved distinct fifo
    · exact (associated.associated _ present).send_head_other reflexive transitive selected payload sender moved
  refine ⟨?_, ?_⟩
  · intro role present
    apply preserves
    apply Bool.eq_true_of_ne_false
    intro absent
    cases (globalStep.preserves_absent role absent).symm.trans present
  · intro role off entry found
    by_cases present : hasParticipant role (.branch (.ready (Global.channel message)) label sorts first rest) = true
    · exact (preserves present).idle_of_absent off found (afterPrunes found)
    · have other : role ≠ message.sender := by
        intro same
        subst role
        apply present
        rw [hasParticipant_split]
        exact Bool.or_eq_true_iff.mpr (.inl
          (hasActingParticipant_of_participates (.ready (.inl rfl))))
      have unchanged := moved.unchanged role other
      have queues := moved.send_queues_congr rfl role
      cases original : before role with
      | none =>
        have sameDomain := moved.same_domain subsort observe role
        simp [original, found] at sameDomain
      | some initial =>
        obtain ⟨empty, ended⟩ := associated.idleOutside role (Bool.eq_false_iff.mpr present) initial original
        have sameType : entry.2 = initial.2 := by simpa [TypingContext.endpoint, found, original] using unchanged
        refine ⟨QueueCongruent.eq_nil ?_ rfl, sameType.symm ▸ ended⟩
        simpa [TypingContext.queues, Event.toCfsm, found, original, empty, other] using queues

/-- A local send on the channel at the head of an associated global type
matches a global send with the same actual payload and preserves association. -/
theorem AssociatedContext.send_head_complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {message : Communication (Fin n) Label SortName} {label : Label} {sorts : List SortName}
    {first : R} {rest : B} {before after : TypingContext n Label SortName Endpoint}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes
      (.branch (.ready (Global.channel message)) label sorts first rest) before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (balanced : BalancedWith (PayloadSubsort subsort) (.branch (.ready (Global.channel message)) label sorts first rest))
    (distinct : (.branch (.ready (Global.channel message)) label sorts first rest : R).distinctLabels)
    {messages : List (Label × List SortName)}
    (fifo : ChannelProjection ((Event.mk .send message).toCfsm.channel)
      (.branch (.ready (Global.channel message)) label sorts first rest) messages) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩
      (.branch (.ready (Global.channel message)) label sorts first rest) residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  have afterPrunes {role : Fin n} {entry : ContextEntry n Label SortName Endpoint}
      (present : after role = some entry) : ∃ tree, Prunes .send observe entry.2 tree :=
    Prunes.exists_of_progress progress .send
      (moved.valid_endpoints functional progress initial (role := role) (by simp [TypingContext.endpoint, present]))
  obtain ⟨_, globalStep⟩ := AssociatedContext.match_send functional Tree.observes_functional reflexive
    (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) (fun _ => trivial)
    (fun available => Prunes.exists_of_progress progress .send
      (moved.valid_endpoints functional progress initial available))
    balanced associated moved rfl
  change SubsortedStep subsort ⟨.send, message⟩ _ _ at globalStep
  cases globalStep with
  | send chosen payload =>
    exact ⟨_, .send chosen payload,
      associated.send_head_preserves reflexive transitive chosen payload moved distinct fifo afterPrunes⟩
  | underReady different _ => exact (different rfl).elim
  | anticipateSend _ different _ => exact (different rfl).elim

end Mpst.Scoped.Async.Association
