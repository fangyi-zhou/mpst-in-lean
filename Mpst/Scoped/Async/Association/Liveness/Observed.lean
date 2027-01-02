import Mpst.Scoped.Async.Association.Context.EndpointMap
import Mpst.Scoped.Async.Association.Variance.Partial
import Mpst.Scoped.Async.Association.Liveness.Projection
import Mpst.Scoped.Async.Association.Projection.Peers

namespace Mpst.Scoped.Local

variable {Role Label SortName A B : Type}

/-- Observe either of two disjoint control representations. Each action
keeps its continuations in the same representation. -/
def Observe.sum (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) :
    Observe Role Label SortName (Sum A B)
  | .inl state, head => ∃ original, left state original ∧ original.map Sum.inl = head
  | .inr state, head => ∃ original, right state original ∧ original.map Sum.inr = head

theorem Observe.sum_left_translates (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) :
    left.Translates (left.sum right) Sum.inl :=
  fun _ _ => Iff.rfl

theorem Observe.sum_right_translates (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) :
    right.Translates (left.sum right) Sum.inr :=
  fun _ _ => Iff.rfl

theorem Observe.sum_functional {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (first : left.Functional) (last : right.Functional) : (left.sum right).Functional := by
  rintro (state | state) _ _ ⟨_, exposed, rfl⟩ ⟨_, other, rfl⟩
  · exact congrArg (Head.map Sum.inl) (first exposed other)
  · exact congrArg (Head.map Sum.inr) (last exposed other)

theorem Observe.Validated.translate {source : Observe Role Label SortName A} {target : Observe Role Label SortName B}
    {translate : A → B} (translation : source.Translates target translate)
    {initial : A} (valid : source.Validated initial) : target.Validated (translate initial) := by
  obtain ⟨invariant, starts, progress⟩ := valid
  refine ⟨fun state => ∃ raw, state = translate raw ∧ invariant raw, ⟨initial, rfl, starts⟩, ?_⟩
  rintro _ ⟨raw, rfl, holds⟩
  obtain ⟨head, seen, labels, next⟩ := progress raw holds
  refine ⟨head.map translate, translation.observe seen, by simpa only [Head.map_labels] using labels, ?_⟩
  intro alt belongs
  rw [Head.alternatives_map] at belongs
  obtain ⟨original, offered, rfl⟩ := List.mem_map.mp belongs
  exact ⟨original.next, rfl, next original offered⟩

/-- Validated controls themselves form an invariant closed under observed
branch continuations. -/
theorem Observe.Validated.progress {observe : Observe Role Label SortName A} {source : A}
    (valid : observe.Validated source) : ∃ head, observe source head ∧
      (head.alternatives.map Alternative.label).Nodup ∧ ∀ alt ∈ head.alternatives, observe.Validated alt.next := by
  obtain ⟨invariant, starts, progress⟩ := valid
  obtain ⟨head, seen, labels, children⟩ := progress source starts
  exact ⟨head, seen, labels, fun alt offered => ⟨invariant, children alt offered, progress⟩⟩

end Mpst.Scoped.Local

namespace Mpst.Scoped.Async.Association

open Local (Observe Alternative Head ObservedStep)
open Local.Async (Action AsyncSubSubsort Tree)

variable {n : Nat} {Label SortName A B : Type}
variable {subsort : SortName → SortName → Prop}
variable {observe : Observe (Fin n) Label SortName A}

private theorem peers_distinct_translate
    {target : Observe (Fin n) Label SortName B} {translate : A → B} (translation : observe.Translates target translate)
    {owner : Fin n} {source : A}
    (separate : EndpointTransition.PeersDistinct (ObservedStep observe) owner source) :
    EndpointTransition.PeersDistinct (ObservedStep target) owner (translate source) := by
  intro trace current next direction other label sorts walked action
  generalize starts : translate source = beginState at walked
  induction walked generalizing source with
  | empty =>
    have step : ObservedStep target direction other label sorts (translate source) next := starts.symm ▸ action
    obtain ⟨_, original, _⟩ := translation.step_before step
    exact separate .empty original
  | @cons earlier start middle finish rest moved _ ih =>
    have taken : ObservedStep target earlier.direction earlier.peer earlier.label earlier.sorts (translate source) middle :=
      starts.symm ▸ moved
    obtain ⟨residual, original, same⟩ := translation.step_before taken
    apply ih (source := residual) ?_ action same
    intro _ _ _ _ _ _ _ continuation step
    exact separate (.cons (event := earlier) original continuation) step

theorem TypingContext.Valid.mapEndpoints {target : Observe (Fin n) Label SortName B} {translate : A → B}
    (translation : observe.Translates target translate) {before : TypingContext n Label SortName A}
    (valid : before.Valid observe) : (before.mapEndpoints translate).Valid target := by
  refine ⟨by simpa using valid.1, ?_⟩
  intro role control present
  rw [TypingContext.mapEndpoints_endpoint] at present
  obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp present
  obtain ⟨validated, separate⟩ := valid.2 found
  exact ⟨validated.translate translation, peers_distinct_translate translation separate⟩

/-- A canonical total context preserves validation and distinct peers after
one communication. The canonical sender queues remain valid. -/
theorem ContextStep.valid_ofConfiguration (functional : observe.Functional)
    {event : FifoEvent n Label SortName} {before after : Configuration n Label SortName A}
    (moved : ContextStep subsort observe event (TypingContext.ofConfiguration before) (TypingContext.ofConfiguration after))
    (valid : (TypingContext.ofConfiguration before).Valid observe) : (TypingContext.ofConfiguration after).Valid observe := by
  refine ⟨SenderQueues.ofFifos_valid after.queues, ?_⟩
  intro role source present
  have progress state (holds : observe.Validated state) :
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, observe.Validated alt.next := by
    obtain ⟨head, seen, _, children⟩ := holds.progress
    exact ⟨head, seen, children⟩
  refine ⟨moved.valid_endpoints functional progress (fun found => (valid.2 found).1) present, ?_⟩
  by_cases active : role = event.subject
  · subst role
    obtain ⟨previous, next, first, last, action⟩ := moved.endpoints
    obtain rfl := Option.some.inj (last.symm.trans present)
    intro walked step
    exact (valid.2 first).2 (.cons (event := endpointAction event) action walked) step
  · exact (valid.2 ((moved.unchanged role active).symm.trans present)).2

/-- Replacement can compare different control representations when
both observers are functional. -/
theorem ContextLive.of_partial_async_subsorts_between [DecidableEq Label] {target : Observe (Fin n) Label SortName B}
    (sourceFunctional : observe.Functional) (targetFunctional : target.Functional)
    {candidate : TypingContext n Label SortName A} {expected : TypingContext n Label SortName B}
    (subtypes : ∀ role, Option.Rel (AsyncSubSubsort subsort observe target) (candidate.endpoint role) (expected.endpoint role))
    (candidateValid : candidate.Valid observe) (expectedValid : expected.Valid target)
    (queues : QueueSubtype subsort candidate.queues.fifos expected.queues.fifos)
    (candidateSafe : ContextSafe (subsort := subsort) (observe := observe) candidate)
    (expectedSafe : ContextSafe (subsort := subsort) (observe := target) expected)
    (live : ContextLive (subsort := subsort) (observe := target) expected) :
    ContextLive (subsort := subsort) (observe := observe) candidate := by
  let combined := observe.sum target
  let left := candidate.mapEndpoints (Sum.inl (β := B))
  let right := expected.mapEndpoints (Sum.inr (α := A))
  have mapsLeft : observe.Translates combined Sum.inl := observe.sum_left_translates target
  have mapsRight : target.Translates combined Sum.inr := observe.sum_right_translates target
  have mappedSubtypes (role : Fin n) : Option.Rel (AsyncSubSubsort subsort combined combined)
      (left.endpoint role) (right.endpoint role) := by
    change Option.Rel _ ((candidate.mapEndpoints Sum.inl).endpoint role) ((expected.mapEndpoints Sum.inr).endpoint role)
    rw [TypingContext.mapEndpoints_endpoint, TypingContext.mapEndpoints_endpoint]
    have related := subtypes role
    generalize candidate.endpoint role = first at related ⊢
    generalize expected.endpoint role = last at related ⊢
    cases related with
    | none => exact .none
    | some subtype => exact .some (Local.Async.AsyncSubBy.translate mapsLeft mapsRight subtype)
  apply (ContextLive.mapEndpoints_iff mapsLeft).mp
  exact ContextLive.of_partial_async_subsorts (Observe.sum_functional sourceFunctional targetFunctional)
    (candidate := left) (expected := right) mappedSubtypes (candidateValid.mapEndpoints mapsLeft)
    (expectedValid.mapEndpoints mapsRight) (by simpa [left, right] using queues)
    (candidateSafe.mapEndpoints mapsLeft) (expectedSafe.mapEndpoints mapsRight)
    ((ContextLive.mapEndpoints_iff mapsRight).mpr live)

section Projection

variable [DecidableEq Label]

local notation "Runtime" => State (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Msg" => Label × List SortName
local notation "Context" => TypingContext n Label SortName A
local notation "ProjectionContext" => TypingContext n Label SortName T

omit [DecidableEq Label] in
private theorem tree_validated {tree : T} (distinct : tree.DistinctLabels) :
    Observe.Validated Tree.observes tree :=
  ⟨Tree.DistinctLabels, distinct, fun state unique => ⟨state.head, rfl, unique.heads rfl⟩⟩

omit [DecidableEq Label] in
private theorem tree_peers_distinct {role : Fin n} {source : T}
    (avoids : source.Avoids (fun _ peer => peer = role)) :
    EndpointTransition.PeersDistinct (ObservedStep Tree.observes) role source := by
  have step_avoids {current next : T} {direction other label sorts}
      (allowed : current.Avoids (fun _ peer => peer = role))
      (moved : ObservedStep Tree.observes direction other label sorts current next) :
      role ≠ other ∧ next.Avoids (fun _ peer => peer = role) := by
    obtain ⟨_, exposed, step⟩ := moved
    cases step with
    | choose member =>
      have constraints := Tree.Avoids.eq_1 _ current ▸ allowed
      change current.head = _ at exposed
      rw [exposed] at constraints
      exact ⟨Ne.symm constraints.1, constraints.2 _ member⟩
  intro trace current next direction other label sorts walked action
  have preserved : current.Avoids (fun _ peer => peer = role) := by
    clear action
    induction walked with
    | empty => exact avoids
    | cons moved _ ih => exact ih (step_avoids avoids moved).2
  exact (step_avoids preserved action).1

private theorem projection_valid {global : Runtime} {reference : ProjectionContext}
    (reflexive : ∀ sort, subsort sort sort) (distinct : global.distinctLabels)
    (balanced : BalancedWith (PayloadSubsort subsort) global)
    (projected : ∀ role, hasParticipant role global = true →
      ∃ queue tree, reference role = some (queue, tree) ∧ Projects Tree.observes role global queue tree)
    (idle : IdleOutside Tree.observes global reference)
    (queues : reference.queues.Valid) :
    reference.Valid Tree.observes := by
  refine ⟨queues, ?_⟩
  intro role source present
  by_cases active : hasParticipant role global = true
  · obtain ⟨queue, tree, found, projection⟩ := projected role active
    have same : tree = source := by simpa [TypingContext.endpoint, found] using present
    subst source
    exact ⟨tree_validated (projection.distinct_labels (ListRelated.refl reflexive) distinct balanced),
      tree_peers_distinct (projection.avoids_self (ListRelated.refl reflexive) balanced)⟩
  · cases found : reference role with
    | none => simp [TypingContext.endpoint, found] at present
    | some entry =>
      have same : entry.2 = source := by simpa [TypingContext.endpoint, found] using present
      have ended := same ▸ (idle role (Bool.eq_false_iff.mpr active) entry found).2
      have unique := Tree.DistinctLabels.of_head ended (by simp [Head.alternatives]) (by simp [Head.alternatives])
      have avoids : source.Avoids (fun _ peer => peer = role) := by
        change source.head = .end at ended
        rw [Tree.Avoids.eq_1, ended]
        exact ⟨trivial, by simp [Head.alternatives]⟩
      exact ⟨tree_validated unique, tree_peers_distinct avoids⟩

private theorem compare_to_projection {global : Runtime} {before : Context}
    (functional : observe.Functional)
    (reflexive : ∀ sort, subsort sort sort)
    (associated : AssociatedContext subsort observe Tree.observes global before) :
    ∃ reference : ProjectionContext,
      (∀ role, hasParticipant role global = true →
        ∃ queue tree, reference role = some (queue, tree) ∧ Projects Tree.observes role global queue tree) ∧
      IdleOutside Tree.observes global reference ∧
      (∀ role, Option.Rel (AsyncSubSubsort subsort observe Tree.observes) (before.endpoint role) (reference.endpoint role)) ∧
      SenderQueues.Subtype subsort before.queues reference.queues := by
  classical
  let stop : T := Tree.graft .end
  let witness (role : Fin n) (active : hasParticipant role global = true) := associated.associated role active
  let projectionAt (role : Fin n) (active : hasParticipant role global = true) :
      ContextEntry n Label SortName T :=
    let projection := (witness role active).choose_spec
    (projection.choose, projection.choose_spec.choose)
  let reference : ProjectionContext := fun role =>
    if active : hasParticipant role global = true then some (projectionAt role active)
    else (before role).map fun _ => ([], stop)
  have selected (role) (active : hasParticipant role global = true) :
      reference role = some (projectionAt role active) := dite_eq_left active
  have matched (role : Fin n) (active : hasParticipant role global = true) :=
    (witness role active).choose_spec.choose_spec.choose_spec
  refine ⟨reference, ?_, ?_, ?_, ?_⟩
  · intro role active
    exact ⟨_, _, selected role active, (matched role active).2.1⟩
  · intro role inactive entry found
    have notActive : ¬ hasParticipant role global = true := by simp [inactive]
    cases seen : before role with
    | none => simp [reference, notActive, seen] at found
    | some _ =>
      have equal : ([], stop) = entry := by simpa [reference, notActive, seen] using found
      exact equal ▸ ⟨rfl, Tree.head_graft _⟩
  · intro role
    by_cases active : hasParticipant role global = true
    · have data := matched role active
      change Option.Rel _ ((before role).map Prod.snd) ((reference role).map Prod.snd)
      rw [selected role active, data.1]
      exact Option.Rel.some data.2.2.2
    · cases seen : before role with
      | none => simp [TypingContext.endpoint, reference, active, seen]
      | some entry =>
        have ended := (associated.idleOutside role (Bool.eq_false_iff.mpr active) entry seen).2
        have structural : Local.HalfSub observe Tree.observes entry.2 stop :=
          Local.HalfSub.of_heads ended (Tree.head_graft _) .end
        have typed := AsyncSubSubsort.of_existing subsort reflexive
          (structural.sync.async functional Tree.observes_functional)
        simpa [TypingContext.endpoint, reference, active, seen] using Option.Rel.some typed
  · intro role
    by_cases active : hasParticipant role global = true
    · have data := matched role active
      change SenderQueueSubtype subsort (((before role).map Prod.fst).getD []) (((reference role).map Prod.fst).getD [])
      rw [selected role active, data.1]
      exact data.2.2.1
    · cases seen : before role with
      | none => simpa [TypingContext.queues, reference, active, seen] using SenderQueueSubtype.refl subsort reflexive []
      | some entry =>
        have empty := (associated.idleOutside role (Bool.eq_false_iff.mpr active) entry seen).1
        simpa [TypingContext.queues, reference, active, seen, empty] using SenderQueueSubtype.refl subsort reflexive []

/-- A validated context associated with a balanced global protocol is
safe, deadlock-free and fair-live. Its live reference consists of the
journal projections on the same domain. -/
theorem AssociatedContext.properties
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    (functional : observe.Functional) {global : Runtime} {before : Context} {queues : Cfsm.Queues n Msg}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (valid : before.Valid observe)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ContextSafe (subsort := subsort) (observe := observe) before ∧
      ContextDeadlockFree (subsort := subsort) (observe := observe) before ∧
      ContextLive (subsort := subsort) (observe := observe) before := by
  have initial {role : Fin n} {control : A} (present : before.endpoint role = some control) : observe.Validated control :=
    (valid.2 present).1
  have progress (control : A) (accepted : observe.Validated control) := accepted.progress
  have safe : ContextSafe (subsort := subsort) (observe := observe) before :=
    associated.safe reflexive transitive functional progress initial distinct balanced fifo
  have deadlockFree : ContextDeadlockFree (subsort := subsort) (observe := observe) before :=
    associated.deadlock_free reflexive transitive functional progress initial distinct balanced fifo
  obtain ⟨reference, projected, idle, subtypes, queueSubtypes⟩ := compare_to_projection functional reflexive associated
  have referenceQueues : reference.queues.Valid := by
    intro role
    have matched := (queueSubtypes role).messagesFor subsort role
    rw [valid.1 role] at matched
    change messagesFor role (reference.queues role) = []
    generalize messagesFor role (reference.queues role) = messages at matched ⊢
    cases matched
    rfl
  have checked := projection_valid reflexive distinct balanced projected idle referenceQueues
  obtain ⟨referenceSafe, referenceLive⟩ :=
    projected_context_safe_live reflexive transitive projected idle distinct balanced fifo
  have compared := (SenderQueues.subtype_iff_fifo_subtype subsort valid.1 referenceQueues).mp queueSubtypes
  exact ⟨safe, deadlockFree, ContextLive.of_partial_async_subsorts_between functional Tree.observes_functional
    subtypes valid checked compared safe referenceSafe referenceLive⟩

end Projection


end Mpst.Scoped.Async.Association
