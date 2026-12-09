import Mpst.Scoped.AsyncAssociation
import Mpst.Scoped.AsyncAssociationSubtypingTransport
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Observe SyncSub)
open Local.Async (SyncSubSubsort SyncSubsortHead Tree)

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
    obtain ⟨actual, equals, sends⟩ := moved.queued
    change actual = message.payloads at equals
    subst actual
    have stays := SenderQueues.send_append sends rfl role
    simpa [Event.toCfsm, other] using stays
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

end Mpst.Scoped.Async.Association
