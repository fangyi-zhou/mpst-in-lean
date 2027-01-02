import Mpst.Scoped.Async.Association.Receive.Preservation
import Mpst.Scoped.Async.Association.Send.Bounds
import Mpst.Scoped.Async.Association.Send.Lifting

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (Prunes SyncSubSubsort Tree)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Fifos" => Cfsm.Queues n (Label × List SortName)

/-- A local send has a matching global send carrying the actual payload.
Subtyping and the endpoint invariants provide its finite cancellation. -/
theorem AssociatedContext.send_complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {message : Communication (Fin n) Label SortName} {global : R}
    {before after : Context} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  have observeValid := progress_of_distinct_labels progress
  have deterministic {source head} (holds : valid source) (seen : observe source head) :
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨other, displayed, labels, children⟩ := progress source holds
    exact functional displayed seen ▸ ⟨labels, children⟩
  have afterValid {role : Fin n} {source : Endpoint} (present : after.endpoint role = some source) : valid source :=
    moved.valid_endpoints functional observeValid initial present
  have afterPrunes {role : Fin n} {entry : ContextEntry n Label SortName Endpoint}
      (present : after role = some entry) : ∃ tree, Prunes .send observe entry.2 tree :=
    Prunes.exists_of_progress observeValid .send (afterValid (role := role) (by simp [TypingContext.endpoint, present]))
  have subject : hasParticipant message.sender global = true :=
    IdleOutside.subject_participates subsort observe functional associated.idleOutside moved
  obtain ⟨entry, queue, endpoint, atEntry, projected, queueSubtype, typed⟩ := associated.associated message.sender subject
  obtain ⟨source, continuation, atSource, atNext, sends⟩ := moved.endpoints
  change before.endpoint message.sender = some source at atSource
  change after.endpoint message.sender = some continuation at atNext
  have current : source = entry.2 := by simpa [TypingContext.endpoint, atEntry] using atSource.symm
  subst source
  have nextValid := afterValid atNext
  have endpointValid := projected.distinct_labels (ListRelated.refl reflexive) distinct balanced
  obtain ⟨_, bounded⟩ := typed.bounded_selected_outputs functional Tree.observes_functional sends
    (fun pruned => pruned.distinct_labels_of nextValid deterministic)
    (fun pruned => pruned.distinct_labels_of endpointValid (fun holds seen => holds.heads seen))
  obtain ⟨candidate, cut, valid, refined⟩ := Local.Async.cancellation_of_bounded_matches endpointValid
    (Prunes.exists_of_progress observeValid .send nextValid) bounded
  obtain ⟨residual, updated, step, projectedAfter, _, compared⟩ :=
    projected.send_of_cancellation_within reflexive cut valid distinct balanced (fifo _)
  have widened := refined.transport_right subsort Tree.observes_functional transitive
    (SyncSubSubsort.of_sync subsort reflexive compared.sync)
  have sender := RoleAssociated.of_send reflexive moved atEntry atNext queueSubtype projectedAfter .refl widened
  exact ⟨residual, step, associated.send_preserves_of_sender reflexive transitive moved step distinct balanced fifo afterPrunes sender⟩

/-- Operational completeness of association for the variance-aware
global semantics. Each context event has a comparable global event,
and the two residuals remain associated. -/
theorem AssociatedContext.complete
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {before after : Context} {event : FifoEvent n Label SortName} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe event before after)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ∃ globalEvent residual, SubsortedStep subsort globalEvent global residual ∧
      EventSubtype subsort event globalEvent.toCfsm ∧ AssociatedContext subsort observe Tree.observes residual after := by
  cases side : event.direction with
  | receive => exact AssociatedContext.receive_complete functional progress initial associated moved side fifo distinct
  | send =>
    let globalEvent := Event.mk .send (Event.ofCfsm event).communication
    have same : globalEvent.toCfsm = event := by
      cases event with
      | mk direction channel message =>
        cases direction
        · rfl
        · cases side
    obtain ⟨residual, step, stillAssociated⟩ := associated.send_complete reflexive transitive functional progress
      initial (same.symm ▸ moved) distinct balanced fifo
    refine ⟨globalEvent, residual, step, ?_, stillAssociated⟩
    rw [same]
    exact ⟨rfl, rfl, rfl, by rw [side]; exact ListRelated.refl reflexive _⟩

end Mpst.Scoped.Async.Association
