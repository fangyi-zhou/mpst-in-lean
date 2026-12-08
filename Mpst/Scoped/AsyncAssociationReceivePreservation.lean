import Mpst.Scoped.AsyncAssociationReceive
import Mpst.Scoped.AsyncAssociationReceiverProjection

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (InputContext Prunes ReceiveContext Tree)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Message" => Label × List SortName
local notation "T" => Tree (Fin n) Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Action" => Event (Fin n) Label SortName

omit [DecidableEq Label] in
private theorem ContextStep.valid_endpoints
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      ∀ alt ∈ head.alternatives, valid alt.next)
    {event : FifoEvent n Label SortName} {before after : Context}
    (moved : ContextStep subsort observe event before after)
    (initial : ∀ {role source}, before.endpoint role = some source → valid source) :
    ∀ {role next}, after.endpoint role = some next → valid next := by
  intro role next present
  by_cases receives : role = event.subject
  · subst role
    obtain ⟨source, final, first, last, head, observed, step⟩ := moved.endpoints
    have same := Option.some.inj (last.symm.trans present)
    subst next
    obtain ⟨oldHead, visible, children⟩ := progress source (initial first)
    obtain rfl := functional visible observed
    cases step with
    | choose member => exact children _ member
  · exact initial ((moved.unchanged role receives).symm.trans present)

private theorem RoleAssociated.receive_receiver (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (distinct : ∀ {source head}, valid source → observe source head → (head.alternatives.map Alternative.label).Nodup)
    {global residual : R} {before after : Context}
    {localEvent : FifoEvent n Label SortName} {globalEvent : Action} {messages : List Message}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : RoleAssociated subsort observe Tree.observes global before globalEvent.communication.receiver)
    (moved : ContextStep subsort observe localEvent before after)
    (step : SubsortedStep subsort globalEvent global residual)
    (receiving : localEvent.direction = .receive) (compared : EventSubtype subsort localEvent globalEvent.toCfsm)
    (fifo : ChannelProjection globalEvent.toCfsm.channel global (globalEvent.toCfsm.message :: messages))
    (distinctGlobal : global.distinctLabels) :
    RoleAssociated subsort observe Tree.observes residual after globalEvent.communication.receiver := by
  have globalReceives : globalEvent.direction = .receive := compared.1.symm.trans receiving
  have subject : localEvent.subject = globalEvent.communication.receiver := by
    rw [compared.subject_eq subsort, Event.toCfsm_subject, Event.subject, globalReceives]
  have peer : Async.peer localEvent = globalEvent.communication.sender := by
    simpa [Async.peer, receiving, Event.toCfsm] using congrArg Cfsm.Channel.sender compared.2.1
  have label : localEvent.message.1 = globalEvent.communication.label := compared.2.2.1
  obtain ⟨entry, projectedQueue, projectedType, entryPresent, projects, queues, subtype⟩ := associated
  obtain ⟨source, next, first, last, localHead, exposed, action⟩ := moved.endpoints
  rw [subject] at first last
  have original : source = entry.2 := by simpa [TypingContext.endpoint, entryPresent] using first.symm
  subst source
  rw [receiving, peer] at action
  have legal := initial first
  obtain ⟨tree, pruning⟩ := Prunes.exists_of_progress progress .send legal
  cases action with
  | choose offered =>
    have input := InputContext.of_subtype_receive Tree.observes _ functional (valid := fun _ => True)
      (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) subtype exposed pruning trivial
    obtain ⟨remaining, projection, cut⟩ := Projects.receive_receiver fifo projects input step globalReceives distinctGlobal
    have residualSubtype := cut.residual_subtype Tree.observes _ _ _ functional Tree.observes_functional
      progress subtype legal exposed (distinct legal exposed) offered label
    cases entryAfter : after globalEvent.communication.receiver with
    | none => simp [TypingContext.endpoint, entryAfter] at last
    | some final =>
      have sameType : final.2 = next := by simpa [TypingContext.endpoint, entryAfter] using last
      have sameQueue := moved.receive_queues_congr receiving compared.2.1 globalEvent.communication.receiver
      have related : QueueCongruent final.1 entry.1 := by
        simpa [TypingContext.queues, entryAfter, queueAfterReceive, entryPresent, globalEvent.communication.distinct.symm]
          using sameQueue
      exact ⟨final, projectedQueue, remaining, entryAfter, projection, queues.congr subsort related .refl,
        sameType.symm ▸ residualSubtype⟩

/-- A receive by an associated context matches a global receive and both
residuals are associated, including idle entries for departed participants. -/
theorem AssociatedContext.receive_complete
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {before after : Context} {event : FifoEvent n Label SortName}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe event before after) (receiving : event.direction = .receive)
    {fifos : Cfsm.Queues n Message} (fifosProject : QueueProjection global fifos)
    (distinctGlobal : global.distinctLabels) :
    ∃ globalEvent residual, SubsortedStep subsort globalEvent global residual ∧
      EventSubtype subsort event globalEvent.toCfsm ∧ AssociatedContext subsort observe Tree.observes residual after := by
  have canObserve (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, observed, _, next⟩ := progress source holds
    exact ⟨head, observed, next⟩
  have distinct {source head} (holds : valid source) (seen : observe source head) :
      (head.alternatives.map Alternative.label).Nodup := by
    obtain ⟨other, before, unique, _⟩ := progress source holds
    exact functional before seen ▸ unique
  obtain ⟨globalEvent, residual, globalStep, comparison⟩ :=
    AssociatedContext.match_receive functional Tree.observes_functional (valid := fun _ => True)
      (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) (fun _ => trivial)
      (fun seen => Prunes.exists_of_progress canObserve .send (initial seen))
      (fun seen head => distinct (initial seen) head)
      fifosProject associated moved receiving
  have globalReceives : globalEvent.direction = .receive := comparison.1.symm.trans receiving
  have subject : event.subject = globalEvent.communication.receiver := by
    rw [comparison.subject_eq subsort, Event.toCfsm_subject, Event.subject, globalReceives]
  have participates := associated.idleOutside.subject_participates subsort observe functional moved
  rw [subject] at participates
  obtain ⟨newFifos, queued, _⟩ := step_projects_queues globalStep fifosProject
  have contents : fifos globalEvent.toCfsm.channel =
      globalEvent.toCfsm.message :: newFifos globalEvent.toCfsm.channel := by
    change globalEvent.toCfsm.direction = .receive at globalReceives
    simpa only [globalReceives] using queued.1
  have receiverAssociated := (associated.associated _ participates).receive_receiver functional canObserve distinct initial
    moved globalStep receiving comparison (contents ▸ fifosProject globalEvent.toCfsm.channel) distinctGlobal
  have afterPrunes {role : Fin n} {entry : ContextEntry n Label SortName Endpoint}
      (present : after role = some entry) : ∃ tree, Prunes .send observe entry.2 tree :=
    Prunes.exists_of_progress canObserve .send
      (moved.valid_endpoints functional canObserve initial (role := role) (by simp [TypingContext.endpoint, present]))
  refine ⟨globalEvent, residual, globalStep, comparison, ?_, ?_⟩
  · intro role active
    by_cases actor : role = globalEvent.communication.receiver
    · exact actor.symm ▸ receiverAssociated
    · exact associated.receive_preserves_other_roles moved globalStep receiving comparison actor active
  · intro role absent entry present
    by_cases actor : role = globalEvent.communication.receiver
    · subst role
      exact receiverAssociated.idle_of_absent absent present (afterPrunes present)
    · exact associated.receive_idle_others moved globalStep receiving comparison actor absent present (afterPrunes present)

end Mpst.Scoped.Async.Association
