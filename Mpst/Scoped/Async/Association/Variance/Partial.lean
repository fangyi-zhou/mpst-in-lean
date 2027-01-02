import Mpst.Scoped.Async.Association.Completion
import Mpst.Scoped.Async.Association.Variance.Definition

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

private theorem Prunes.head_withEnd_none {observe : Observe Role Label SortName A} {resolve : Direction}
    {tree : Tree Role Label SortName} (pruned : Prunes resolve observe.withEnd none tree) :
    Tree.observes tree .end := by
  obtain ⟨head, seen, rule⟩ := pruned.heads
  change head = .end at seen
  rw [seen] at rule
  change tree.head = .end
  generalize tree.head = visible at rule ⊢
  cases rule
  rfl

/-- Related optional controls refine after omission is interpreted as
termination. Present controls are transported through the head map. -/
theorem AsyncSubBy.withEnd {refines : Path (Action Role Label SortName) → Path (Action Role Label SortName) → Prop}
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (ends : refines .end .end) {before after}
    (related : Option.Rel (AsyncSubBy refines left right) before after) :
    AsyncSubBy refines left.withEnd right.withEnd before after := by
  cases related with
  | none =>
    intro output prunedOutput input prunedInput
    exact ⟨.end, .end, (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, prunedOutput.head_withEnd_none⟩),
      (Follows.eq_1 _ _ _).mpr (.inl ⟨rfl, prunedInput.head_withEnd_none⟩), ends⟩
  | some subtype => exact subtype.translate left.withEnd_translates right.withEnd_translates

end Mpst.Scoped.Local.Async

namespace Mpst.Scoped.Async.Association

open Local (Observe Alternative Head ObservedStep)
open Local.Async (AsyncSub AsyncSubSubsort AsyncSubBy RefinesSubsort Refines Action)

variable {n : Nat} {Label SortName Control : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Control}

local notation "Context" => TypingContext n Label SortName Control
local notation "Act" => Action (Fin n) Label SortName

/-- The operational hypotheses for replacing a journal context's endpoints.
Queues address other roles, and each present control has a validated,
non-self-communicating unfolding. -/
def TypingContext.Valid (context : Context) (observe : Observe (Fin n) Label SortName Control) : Prop :=
  context.queues.Valid ∧ ∀ {role source}, context.endpoint role = some source →
    observe.Validated source ∧ EndpointTransition.PeersDistinct (ObservedStep observe) role source

private theorem validated_withEnd {source : Option Control}
    (valid : ∀ {control}, source = some control → observe.Validated control) :
    observe.withEnd.Validated source := by
  cases source with
  | none =>
    refine ⟨(· = none), rfl, ?_⟩
    rintro _ rfl
    exact ⟨.end, rfl, by simp [Head.alternatives], by simp [Head.alternatives]⟩
  | some control =>
    obtain ⟨invariant, initial, progress⟩ := valid rfl
    let lifted (state : Option Control) := ∃ present, state = some present ∧ invariant present
    refine ⟨lifted, ⟨control, rfl, initial⟩, ?_⟩
    rintro _ ⟨state, rfl, holds⟩
    obtain ⟨head, seen, labels, children⟩ := progress state holds
    refine ⟨head.map some, observe.withEnd_translates.observe seen, by simpa only [Head.map_labels] using labels, ?_⟩
    intro alt member
    rw [Head.alternatives_map] at member
    obtain ⟨original, offered, rfl⟩ := List.mem_map.mp member
    exact ⟨original.next, rfl, children original offered⟩

private theorem peers_distinct_withEnd {role : Fin n} {source : Option Control}
    (valid : ∀ {control}, source = some control → EndpointTransition.PeersDistinct (ObservedStep observe) role control) :
    EndpointTransition.PeersDistinct (ObservedStep observe.withEnd) role source := by
  intro trace current next direction other label sorts walked action
  induction walked with
  | empty =>
    obtain ⟨before, after, seen, _, moved⟩ := action.before_withEnd
    exact valid seen .empty moved
  | @cons earlier start middle finish rest moved _ ih =>
    obtain ⟨before, after, arrivedFrom, arrivedAt, moved⟩ := ObservedStep.before_withEnd moved
    let original : Act := earlier
    apply ih ?_ action
    intro control same
    have eq := Option.some.inj (arrivedAt.symm.trans same)
    subst control
    intro _ _ _ _ _ _ _ follows step
    exact valid arrivedFrom (.cons (event := original) moved follows) step

theorem TypingContext.Valid.completeConfiguration {context : Context} (valid : context.Valid observe) :
    ∀ role, observe.withEnd.Validated (context.completeConfiguration.endpoints role) ∧
      EndpointTransition.PeersDistinct (ObservedStep observe.withEnd) role (context.completeConfiguration.endpoints role) :=
  fun _role => ⟨validated_withEnd (fun found => (valid.2 found).1), peers_distinct_withEnd (fun found => (valid.2 found).2)⟩

/-- Replacing the present endpoints of a partial context by asynchronous
subtypes preserves liveness when the initial FIFOs agree. -/
theorem ContextLive.of_partial_async_subtypes
    (functional : observe.Functional) {candidate expected : Context}
    (subtypes : ∀ role, Option.Rel (AsyncSub observe observe) (candidate.endpoint role) (expected.endpoint role))
    (validCandidate : candidate.Valid observe) (validExpected : expected.Valid observe)
    (queues : candidate.queues.fifos = expected.queues.fifos)
    (live : ContextLive (subsort := Eq) (observe := observe) expected) :
    ContextLive (subsort := Eq) (observe := observe) candidate := by
  apply (ContextLive.completeConfiguration_iff validCandidate.1).mp
  exact ContextLive.of_observed_async_subtypes (Observe.withEnd_functional functional)
    (candidate := candidate.completeConfiguration) (expected := expected.completeConfiguration)
    (fun role => AsyncSubBy.withEnd (Refines.refl .end) (subtypes role))
    validCandidate.completeConfiguration validExpected.completeConfiguration queues
    ((ContextLive.completeConfiguration_iff validExpected.1).mpr live)

/-- Asynchronous replacement with covariant initial queues preserves
fair liveness in safe partial journal contexts with the same domain. -/
theorem ContextLive.of_partial_async_subsorts
    (functional : observe.Functional) {candidate expected : Context}
    (subtypes : ∀ role, Option.Rel (AsyncSubSubsort subsort observe observe) (candidate.endpoint role) (expected.endpoint role))
    (validCandidate : candidate.Valid observe) (validExpected : expected.Valid observe)
    (queues : QueueSubtype subsort candidate.queues.fifos expected.queues.fifos)
    (safeCandidate : ContextSafe (subsort := subsort) (observe := observe) candidate)
    (safeExpected : ContextSafe (subsort := subsort) (observe := observe) expected)
    (live : ContextLive (subsort := subsort) (observe := observe) expected) :
    ContextLive (subsort := subsort) (observe := observe) candidate := by
  apply (ContextLive.completeConfiguration_iff validCandidate.1).mp
  exact ContextLive.of_observed_async_subsorts (Observe.withEnd_functional functional)
    (candidate := candidate.completeConfiguration) (expected := expected.completeConfiguration)
    (fun role => AsyncSubBy.withEnd (RefinesSubsort.of_step subsort .end) (subtypes role))
    validCandidate.completeConfiguration validExpected.completeConfiguration queues
    ((ContextSafe.completeConfiguration_iff validCandidate.1).mpr safeCandidate)
    ((ContextSafe.completeConfiguration_iff validExpected.1).mpr safeExpected)
    ((ContextLive.completeConfiguration_iff validExpected.1).mpr live)

end Mpst.Scoped.Async.Association
