import Mpst.Scoped.AsyncAssociationQueueProgress

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe)
open Local.Async (InputContext Prunes Tree)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Context" => TypingContext n Label SortName Endpoint
local notation "Msg" => Label × List SortName
local notation "Fifos" => Cfsm.Queues n Msg

/-- At every reachable context, a queued head and an exposed input
on the same channel agree on the label and have compatible payloads. -/
def ContextSafe (context : Context) : Prop :=
  ∀ {trace after}, Run (ContextStep subsort observe) trace context after →
    ∀ {channel : Cfsm.Channel n} {source first rest label payload tail},
      after.endpoint channel.receiver = some source →
      observe source (.choice .receive channel.sender first rest) →
      after.queues.fifos channel = (label, payload) :: tail →
      ∃ alt ∈ first :: rest, label = alt.label ∧ PayloadSubsort subsort payload alt.sorts

/-- Every reachable context with no enabled transition has empty queues
and terminated endpoints. -/
def ContextDeadlockFree (context : Context) : Prop :=
  ∀ {trace after}, Run (ContextStep subsort observe) trace context after →
    (∀ event next, ¬ ContextStep subsort observe event after next) →
    ∀ role entry, after role = some entry → entry.1 = [] ∧ observe entry.2 .end

variable [DecidableEq Label]

/-- Replay a finite context reduction and retain the invariants needed
for subsequent matching. -/
theorem AssociatedContext.replay_run
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {queues : Fifos} {before after : Context} {trace}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projection : QueueProjection global queues)
    (run : Run (ContextStep subsort observe) trace before after) :
    ∃ residual fifos,
      AssociatedContext subsort observe Tree.observes residual after ∧
      residual.distinctLabels ∧ BalancedWith (PayloadSubsort subsort) residual ∧
      QueueProjection residual fifos ∧ ∀ {role source}, after.endpoint role = some source → valid source := by
  have observes (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  induction run generalizing global queues with
  | empty => exact ⟨global, queues, associated, distinct, balanced, projection, @initial⟩
  | cons moved path ih =>
    obtain ⟨_, next, matched, _, related⟩ :=
      associated.complete reflexive transitive functional progress initial moved distinct balanced projection
    obtain ⟨_, _, fifo⟩ := step_projects_queues matched projection
    exact ih (fun {_ _} present => moved.valid_endpoints functional observes initial present)
      related (matched.preserves_distinctLabels distinct) (BalancedWith.step balanced matched) fifo

/-- An exposed input and the actual FIFO head are compatible in an
asynchronously associated cut. -/
theorem AssociatedContext.accepts_fifo_head
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional)
    {global : R} {before : Context} {queues : Fifos} {channel : Cfsm.Channel n}
    {source first rest label payload tail}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (projected : QueueProjection global queues)
    (present : before.endpoint channel.receiver = some source)
    (visible : observe source (.choice .receive channel.sender first rest))
    (queued : before.queues.fifos channel = (label, payload) :: tail)
    (prunable : ∃ tree, Prunes .send observe source tree) :
    ∃ alt ∈ first :: rest, label = alt.label ∧ PayloadSubsort subsort payload alt.sorts := by
  have participates : hasParticipant channel.receiver global = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    cases found : before channel.receiver with
    | none => simp [TypingContext.endpoint, found] at present
    | some entry =>
      have same : entry.2 = source := by simpa [TypingContext.endpoint, found] using present
      have ended := (associated.idleOutside _ absent entry found).2
      cases functional (same ▸ ended) visible
  obtain ⟨entry, _, reference, found, projection, _, typed⟩ := associated.associated channel.receiver participates
  have same : entry.2 = source := by simpa [TypingContext.endpoint, found] using present
  have compared := associated.fifo_subtype projected channel
  rw [queued] at compared
  generalize contents : queues channel = referenceContents at compared
  cases compared with
  | @cons _ expected _ remaining payloadBelow _ =>
    obtain ⟨_, pruned⟩ := prunable
    have input := InputContext.of_subtype_receive Tree.observes channel.sender functional
      (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
      (same ▸ typed) visible pruned trivial
    obtain ⟨_, _, alt, offered, sameLabel, accepted⟩ :=
      projection.receive_of_fifo_head (sendPayload := PayloadSubsort subsort) Tree.observes_functional
        (contents ▸ projected channel) input
    exact ⟨alt, offered, payloadBelow.1.trans sameLabel, ListRelated.trans (related := subsort) transitive payloadBelow.2 accepted⟩

/-- Asynchronously associated contexts preserve the journal's safety
property at every reachable state. -/
theorem AssociatedContext.safe
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {before : Context} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projected : QueueProjection global queues) :
    ContextSafe (subsort := subsort) (observe := observe) before := by
  intro _ after run channel source first rest label payload tail present visible queued
  obtain ⟨residual, _, related, _, _, fifo, validAfter⟩ :=
    associated.replay_run reflexive transitive functional progress initial distinct balanced projected run
  have observes (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  exact related.accepts_fifo_head (subsort := subsort) transitive functional fifo present visible queued
    (Prunes.exists_of_progress observes .send (validAfter present))

private theorem Projects.has_global_step
    (reflexive : ∀ sort, subsort sort sort)
    {global : R} {role : Fin n} {queue : List (Fin n × Msg)} {tree : T}
    (projected : Projects Tree.observes role global queue tree)
    (participates : hasParticipant role global = true) :
    ∃ event after, SubsortedStep subsort event global after := by
  obtain ⟨_, _, _, exposed, root⟩ := projected.heads
  have ready {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
      {first : R} {rest : Alternatives (Fin n) Label SortName 0}
      (visible : Term.Exposes global (.branch (.ready channel) label sorts first rest)) :
      ∃ event after, SubsortedStep subsort event global after := by
    let message : Communication (Fin n) Label SortName :=
      ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
    exact ⟨⟨.send, message⟩, _, .of_exposes visible (.send .here (ListRelated.refl reflexive sorts))⟩
  have pending {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {next : R}
      (visible : Term.Exposes global (.branch (.pending channel 0) label sorts next .nil)) :
      ∃ event after, SubsortedStep subsort event global after := by
    let message : Communication (Fin n) Label SortName :=
      ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
    exact ⟨⟨.receive, message⟩, next, .of_exposes visible .receive⟩
  cases root with
  | «end» => exact Bool.noConfusion (participates.symm.trans (hasParticipant_exposes role exposed).symm)
  | readyActive | readyHidden => exact ready exposed
  | pendingReceiver | pendingSender | pendingHidden => exact pending exposed

/-- If an associated context is stuck, the protocol has no participants.
The idle-entry invariant then forces termination and empty queues. -/
theorem AssociatedContext.terminated_of_stuck
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {before : Context} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (balanced : BalancedWith (PayloadSubsort subsort) global) (projection : QueueProjection global queues)
    (stuck : ∀ event after, ¬ ContextStep subsort observe event before after) :
    ∀ role entry, before role = some entry → entry.1 = [] ∧ observe entry.2 .end := by
  intro role entry found
  by_cases present : hasParticipant role global = true
  · obtain ⟨_, _, _, _, projected, _, _⟩ := associated.associated role present
    obtain ⟨_, _, proposed⟩ := projected.has_global_step (subsort := subsort) reflexive present
    obtain ⟨event, after, moved⟩ :=
      associated.has_step reflexive transitive functional progress initial proposed balanced projection
    exact (stuck event after moved).elim
  · exact associated.idleOutside role (Bool.eq_false_iff.mpr present) entry found

/-- Asynchronously associated contexts cannot reach a nonterminal
stuck state. -/
theorem AssociatedContext.deadlock_free
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {valid : Endpoint → Prop}
    (progress : ∀ source, valid source → ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    {global : R} {before : Context} {queues : Fifos}
    (initial : ∀ {role source}, before.endpoint role = some source → valid source)
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projected : QueueProjection global queues) :
    ContextDeadlockFree (subsort := subsort) (observe := observe) before := by
  intro _ after run stuck
  obtain ⟨_, _, related, _, balancedAfter, fifo, validAfter⟩ :=
    associated.replay_run reflexive transitive functional progress initial distinct balanced projected run
  have observes (source : Endpoint) (holds : valid source) :
      ∃ head, observe source head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress source holds
    exact ⟨head, seen, children⟩
  exact related.terminated_of_stuck reflexive transitive functional observes validAfter balancedAfter fifo stuck

end Mpst.Scoped.Async.Association
