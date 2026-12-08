import Mpst.Scoped.AsyncAssociationSubsort
import Mpst.Scoped.AsyncChannelOrder
import Mpst.Scoped.AsyncSubtyping

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (ListRelated PayloadSubsort)

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

variable (subsort : SortName → SortName → Prop)

/-- Local action comparison preserves the direction, peer and label.
Output payloads are covariant and input payloads are contravariant. -/
def Action.Subsort (first last : Act) : Prop :=
  first.direction = last.direction ∧ first.peer = last.peer ∧ first.label = last.label ∧
    match first.direction with
    | .send => PayloadSubsort subsort first.sorts last.sorts
    | .receive => PayloadSubsort subsort last.sorts first.sorts

theorem Action.Subsort.refl (reflexive : ∀ sort, subsort sort sort) (action : Act) :
    Action.Subsort subsort action action := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases action.direction <;> exact ListRelated.refl reflexive action.sorts

theorem Action.Subsort.trans (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {first middle last : Act} (left : Action.Subsort subsort first middle)
    (right : Action.Subsort subsort middle last) : Action.Subsort subsort first last := by
  obtain ⟨directions, peers, labels, sorts⟩ := left
  obtain ⟨direction', peer', label', sorts'⟩ := right
  refine ⟨directions.trans direction', peers.trans peer', labels.trans label', ?_⟩
  rw [← directions] at sorts'
  cases direction : first.direction <;> simp only [direction] at sorts sorts'
  · exact ListRelated.trans (related := subsort) transitive sorts sorts'
  · exact ListRelated.trans (related := subsort) transitive sorts' sorts

theorem Action.subsort_eq_iff {first last : Act} : Action.Subsort Eq first last ↔ first = last := by
  refine ⟨?_, fun equal => equal ▸ Action.Subsort.refl Eq (fun _ => rfl) first⟩
  rcases first with ⟨direction, peer, label, sorts⟩
  rcases last with ⟨direction', peer', label', sorts'⟩
  rintro ⟨rfl, rfl, rfl, compared⟩
  cases direction
  · have same : sorts = sorts' := ListRelated.eq_iff.mp compared
    cases same
    rfl
  · have same : sorts' = sorts := ListRelated.eq_iff.mp compared
    cases same
    rfl

namespace Refinement

/-- One SISO rule with the payload comparison of the journal's Definition 5.
The overtaking constraints and the preserved continuation action set are
the same as in equality-payload refinement. -/
inductive SubsortRule (next : Linear → Linear → Prop) : Linear → Linear → Prop where
  | end : SubsortRule next .end .end
  | matchAction (action reference : Act) (skipped : List Act) (left right : Linear) :
      action.Subsort subsort reference →
      (∀ prior ∈ skipped, action.CanOvertake prior) →
      (skipped ≠ [] → SameActions left (.prepend skipped right)) →
      next left (.prepend skipped right) →
      SubsortRule next (.cons action left) (.prepend skipped (.cons reference right))

theorem SubsortRule.mono {rel rel' : Linear → Linear → Prop} {left right : Linear}
    (step : SubsortRule subsort rel left right) (included : ∀ {a b}, rel a b → rel' a b) :
    SubsortRule subsort rel' left right := by
  cases step with
  | «end» => exact .end
  | matchAction action reference skipped left right payload legal preserves next =>
    exact .matchAction action reference skipped left right payload legal preserves (included next)

end Refinement

/-- SISO refinement with subsorting of payload types. -/
def RefinesSubsort (left right : Linear) : Prop :=
  Refinement.SubsortRule subsort RefinesSubsort left right
coinductive_fixpoint monotonicity by
  intro first last included left right step
  exact step.mono subsort (fun next => included _ _ next)

theorem RefinesSubsort.step {left right : Linear} (related : RefinesSubsort subsort left right) :
    Refinement.SubsortRule subsort (RefinesSubsort subsort) left right :=
  RefinesSubsort.eq_1 subsort left right ▸ related

theorem RefinesSubsort.of_step {left right : Linear}
    (step : Refinement.SubsortRule subsort (RefinesSubsort subsort) left right) :
    RefinesSubsort subsort left right :=
  (RefinesSubsort.eq_1 subsort left right).mpr step

theorem RefinesSubsort.cons {action reference : Act} {left right : Linear}
    (comparison : action.Subsort subsort reference) (related : RefinesSubsort subsort left right) :
    RefinesSubsort subsort (.cons action left) (.cons reference right) :=
  .of_step subsort (.matchAction action reference [] left right comparison (by simp) (by simp) related)

theorem RefinesSubsort.of_existing (reflexive : ∀ sort, subsort sort sort)
    {left right : Linear} (related : Refines left right) : RefinesSubsort subsort left right := by
  apply RefinesSubsort.coinduct subsort Refines ?_ left right related
  intro left right next
  cases next.step with
  | «end» => exact .end
  | matchAction action skipped left right legal preserves continues =>
    exact .matchAction action action skipped left right (Action.Subsort.refl subsort reflexive action)
      legal preserves continues

theorem refinesSubsort_eq_iff {left right : Linear} :
    RefinesSubsort Eq left right ↔ Refines left right := by
  refine ⟨?_, RefinesSubsort.of_existing Eq (fun _ => rfl)⟩
  intro related
  apply Refines.coinduct (RefinesSubsort Eq) ?_ left right related
  intro left right next
  cases next.step Eq with
  | «end» => exact .end
  | matchAction action reference skipped left right compared legal preserves continues =>
    obtain rfl := Action.subsort_eq_iff.mp compared
    exact .matchAction action skipped left right legal preserves continues

namespace Path

/-- Map the actions of a finite or infinite path, preserving its length. -/
def map (f : A → B) (source : Path A) : Path B :=
  ⟨fun i => (source.atIndex i).map f, fun i ended => by
    have empty := Option.map_eq_none_iff.mp ended
    rw [source.staysEnded i empty]
    rfl⟩

@[simp] theorem map_end (f : A → B) : Path.map f .end = .end := rfl

@[simp] theorem map_cons (f : A → B) (first : A) (rest : Path A) :
    (Path.cons first rest).map f = .cons (f first) (rest.map f) := by
  apply Path.ext
  funext i
  cases i <;> rfl

theorem map_prepend (f : A → B) (actions : List A) (rest : Path A) :
    (Path.prepend actions rest).map f = .prepend (actions.map f) (rest.map f) := by
  induction actions with
  | nil => rfl
  | cons first rest ih => simp [ih]

theorem occurs_map (f : A → B) (source : Path A) (test : B → Prop) :
    (source.map f).Occurs test ↔ source.Occurs (fun action => test (f action)) := by
  constructor
  · rintro ⟨index, action, seen, property⟩
    change (source.atIndex index).map f = some action at seen
    obtain ⟨original, present, rfl⟩ := Option.map_eq_some_iff.mp seen
    exact ⟨index, original, present, property⟩
  · rintro ⟨index, action, seen, property⟩
    exact ⟨index, f action, by simp [map, seen], property⟩

end Path

/-- The part of a local action that controls matching and overtaking. -/
def Action.erasePayloads (action : Act) : Action Role Label Unit :=
  ⟨action.direction, action.peer, action.label, []⟩

theorem Action.Subsort.erasePayloads {first last : Act} (compared : Action.Subsort subsort first last) :
    first.erasePayloads = last.erasePayloads := by
  unfold Action.erasePayloads
  rw [compared.1, compared.2.1, compared.2.2.1]

private theorem sameActions_erasePayloads_iff {left right : Linear} :
    SameActions (left.map Action.erasePayloads) (right.map Action.erasePayloads) ↔ SameActions left right := by
  simp [SameActions, Path.occurs_map, Action.erasePayloads]

/-- Erasing payloads lets the existing refinement check the same
reorderings and continuation obligations. -/
theorem RefinesSubsort.erasePayloads {left right : Linear} (related : RefinesSubsort subsort left right) :
    Refines (left.map Action.erasePayloads) (right.map Action.erasePayloads) := by
  let transported : Path (Action Role Label Unit) → Path (Action Role Label Unit) → Prop :=
    fun u v => ∃ first last, RefinesSubsort subsort first last ∧
      u = first.map Action.erasePayloads ∧ v = last.map Action.erasePayloads
  apply Refines.coinduct transported ?_ _ _ ⟨left, right, related, rfl, rfl⟩
  rintro _ _ ⟨first, last, related, rfl, rfl⟩
  cases related.step subsort with
  | «end» => exact .end
  | matchAction action reference skipped left right compared legal preserves next =>
    rw [Path.map_cons, Path.map_prepend, Path.map_cons, ← compared.erasePayloads subsort]
    refine .matchAction action.erasePayloads (skipped.map Action.erasePayloads) _ _ ?_ ?_ ?_
    · intro prior member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact legal original present
    · intro nonempty
      rw [← Path.map_prepend]
      exact sameActions_erasePayloads_iff.mpr (preserves (fun empty => nonempty (empty ▸ rfl)))
    · exact ⟨left, .prepend skipped right, next, rfl, (Path.map_prepend _ _ _).symm⟩

theorem RefinesSubsort.sameActions {left right : Linear} (related : RefinesSubsort subsort left right) :
    SameActions left right :=
  sameActions_erasePayloads_iff.mp (related.erasePayloads subsort).sameActions

/-- Payload variance preserves the ordered labels on each directional
channel. Finite prefixes of the payload-erased streams are identical. -/
theorem RefinesSubsort.channel_prefix_iff {left right : Linear} {channel : Direction × Role}
    {trace : List (Action Role Label Unit)} (related : RefinesSubsort subsort left right) :
    ChannelPrefix channel (left.map Action.erasePayloads) trace ↔
      ChannelPrefix channel (right.map Action.erasePayloads) trace :=
  (related.erasePayloads subsort).channel_prefix_iff

/-- The journal's SO/SI subtyping with payload subsorting, over the same
observations and path decomposition as equality-payload subtyping. -/
abbrev AsyncSubSubsort (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (a : A) (b : B) : Prop :=
  AsyncSubBy (RefinesSubsort subsort) left right a b

theorem AsyncSubSubsort.of_existing {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (reflexive : ∀ sort, subsort sort sort) {first : A} {last : B}
    (related : AsyncSub left right first last) : AsyncSubSubsort subsort left right first last :=
  AsyncSubBy.mono related (RefinesSubsort.of_existing subsort reflexive)

theorem asyncSubSubsort_eq_iff {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {first : A} {last : B} : AsyncSubSubsort Eq left right first last ↔ AsyncSub left right first last :=
  ⟨fun related => AsyncSubBy.mono related refinesSubsort_eq_iff.mp,
    AsyncSubSubsort.of_existing Eq (fun _ => rfl)⟩

abbrev AsyncSubtypeSubsort (left right : Local Role Label SortName 0) : Prop :=
  AsyncSubSubsort subsort observes observes left right

end Mpst.Scoped.Local.Async
