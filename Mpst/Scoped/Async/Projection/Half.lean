import Mpst.Scoped.Async.Participation
import Mpst.Scoped.Async.Projection.Queue
import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Async

open Mpst.Scoped.Local (Alternative Head Observe ObservedStep)

variable {n : Nat} {Label SortName : Type}
variable {EndpointState Target : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "L" => Endpoint n Label SortName
local notation "H" => Head (Fin n) Label SortName

/-- An action visible to the role at the current global interaction. -/
inductive VisibleTo (role : Fin n) : Phase (Fin n) → Direction → Fin n → Prop where
  | readySend : role = channel.sender → VisibleTo role (.ready channel) .send channel.receiver
  | readyReceive : role = channel.receiver → VisibleTo role (.ready channel) .receive channel.sender
  | pendingReceive : role = channel.receiver → VisibleTo role (.pending channel selected) .receive channel.sender

/-- Finite exposure of every next menu of the role. For a hidden ready
choice every branch contributes. For a pending choice only the receiver
retains the original menu. -/
inductive CompatibleHead (role : Fin n) (related : G → EndpointState → Prop) :
    G → H EndpointState → Prop where
  | absent : ¬ Participates role global → CompatibleHead role related global .end
  | unfold : CompatibleHead role related body.unfold head → CompatibleHead role related (.mu body) head
  | visible {other : Fin n} :
      VisibleTo role phase direction other →
      Head.Half (fun localType global => related global localType) head
        (.choice direction other ⟨label, sorts, first⟩ rest.alternatives) →
      CompatibleHead role related (.branch phase label sorts first rest) head
  | readyHidden :
      role ≠ channel.sender → role ≠ channel.receiver →
      (∀ {label sorts next index}, At label sorts next index (.cons firstLabel firstSorts first rest) →
        CompatibleHead role related next head) →
      CompatibleHead role related (.branch (.ready channel) firstLabel firstSorts first rest) head
  | pendingHidden :
      role ≠ channel.receiver →
      At picked payloads next selected (.cons label sorts first rest) →
      CompatibleHead role related next head →
      CompatibleHead role related (.branch (.pending channel selected) label sorts first rest) head

theorem CompatibleHead.mono {role : Fin n} {left right : G → EndpointState → Prop}
    {global : G} {head : H EndpointState} (compatible : CompatibleHead role left global head)
    (included : ∀ {global state}, left global state → right global state) :
    CompatibleHead role right global head := by
  induction compatible with
  | absent off => exact .absent off
  | unfold _ ih => exact .unfold ih
  | visible seen menu => exact .visible seen (menu.mono included)
  | readyHidden sender receiver _ ih => exact .readyHidden sender receiver ih
  | pendingHidden receiver selected _ ih => exact .pendingHidden receiver selected ih

theorem CompatibleHead.map {role : Fin n} {left : G → EndpointState → Prop} {right : G → Target → Prop}
    {global : G} {head : H EndpointState} (compatible : CompatibleHead role left global head)
    (map : EndpointState → Target) (included : ∀ {global state}, left global state → right global (map state)) :
    CompatibleHead role right global (head.map map) := by
  induction compatible with
  | absent off => exact .absent off
  | unfold _ ih => exact .unfold ih
  | visible seen menu => exact .visible seen (menu.map_left map included)
  | readyHidden sender receiver _ ih => exact .readyHidden sender receiver ih
  | pendingHidden receiver selected _ ih => exact .pendingHidden receiver selected ih

/-- Runtime compatibility through half subtyping. The endpoint supplies a
deterministic head and covers all exposed global menus with the same output
labels. Matching continuations remain compatible. -/
def Compatible (observe : Observe (Fin n) Label SortName EndpointState)
    (role : Fin n) (global : G) (localType : EndpointState) : Prop :=
  ∃ head, observe localType head ∧ (head.alternatives.map Alternative.label).Nodup ∧
    CompatibleHead role (Compatible observe role) global head
coinductive_fixpoint monotonicity by
  intro left right included global state compatible
  obtain ⟨head, observed, unique, covers⟩ := compatible
  exact ⟨head, observed, unique, covers.mono (fun h => included _ _ h)⟩

theorem Compatible.heads {observe : Observe (Fin n) Label SortName EndpointState} {role : Fin n}
    {global : G} {localType : EndpointState} (compatible : Compatible observe role global localType) :
    ∃ head, observe localType head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      CompatibleHead role (Compatible observe role) global head :=
  Compatible.eq_1 observe role global localType ▸ compatible

theorem Compatible.of_head {observe : Observe (Fin n) Label SortName EndpointState} {role : Fin n}
    {global : G} {localType : EndpointState} {head : H EndpointState}
    (observed : observe localType head) (unique : (head.alternatives.map Alternative.label).Nodup)
    (covers : CompatibleHead role (Compatible observe role) global head) :
    Compatible observe role global localType :=
  (Compatible.eq_1 observe role global localType).symm ▸ ⟨head, observed, unique, covers⟩

theorem Compatible.deterministic {observe : Observe (Fin n) Label SortName EndpointState}
    {role : Fin n} {global : G} {state after other : EndpointState} {dir : Direction} {actor : Fin n}
    {label : Label} {sorts : List SortName} (functional : observe.Functional)
    (compatible : Compatible observe role global state)
    (left : ObservedStep observe dir actor label sorts state after)
    (right : ObservedStep observe dir actor label sorts state other) :
    after = other := by
  obtain ⟨_, seen, unique, _⟩ := compatible.heads
  obtain ⟨_, seesLeft, left⟩ := left
  obtain ⟨_, seesRight, right⟩ := right
  obtain rfl := functional seen seesLeft
  obtain rfl := functional seen seesRight
  exact left.deterministic unique right

theorem At.alternative_mem {label : Label} {sorts : List SortName} {next : G} {index : Nat}
    {branches : Alternatives (Fin n) Label SortName 0} (selected : At label sorts next index branches) :
    (⟨label, sorts, next⟩ : Alternative Label SortName G) ∈ branches.alternatives := by
  induction selected with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

theorem At.exists_of_alternative {label : Label} {sorts : List SortName} {next : G}
    {branches : Alternatives (Fin n) Label SortName 0}
    (offered : (⟨label, sorts, next⟩ : Alternative Label SortName G) ∈ branches.alternatives) :
    ∃ index, At label sorts next index branches := by
  have found := (branches.selects_iff_mem).mpr offered
  clear offered

  induction found with
  | here => exact ⟨0, .here⟩
  | there _ ih =>
    obtain ⟨index, tail⟩ := ih
    exact ⟨index + 1, .there tail⟩

theorem At.exists_of_choice {label chosen : Label} {sorts payloads : List SortName} {first next : G}
    {rest : Alternatives (Fin n) Label SortName 0}
    (offered : (⟨chosen, payloads, next⟩ : Alternative Label SortName G) ∈
      ⟨label, sorts, first⟩ :: rest.alternatives) :
    ∃ index, At chosen payloads next index (.cons label sorts first rest) :=
  At.exists_of_alternative (branches := .cons label sorts first rest) offered

abbrev HalfProjects (role : Fin n) (global : G) (localType : L) : Prop :=
  Compatible Local.observes role global localType

/-- The local endpoints cover the residual protocol, and every directed
queue holds the messages accounted for by that residual. -/
def HalfProjectsConfiguration (global : G) (configuration : Configuration n Label SortName) : Prop :=
  (∀ role, HalfProjects role global (configuration.endpoints role)) ∧ QueueProjection global configuration.queues

/-- A representation that preserves each full menu and the correspondence
of its successors also preserves runtime compatibility. -/
theorem Compatible.of_representation {original : Observe (Fin n) Label SortName EndpointState}
    {targetObserve : Observe (Fin n) Label SortName Target} {role : Fin n}
    {represented : EndpointState → Target → Prop}
    (functional : original.Functional)
    (exposes : ∀ {state target}, represented state target →
      ∃ (map : EndpointState → Target) (head : H EndpointState), original state head ∧ targetObserve target (head.map map) ∧
        ∀ next, represented next (map next))
    {global : G} {state : EndpointState} {target : Target}
    (compatible : Compatible original role global state) (representation : represented state target) :
    Compatible targetObserve role global target := by
  let transported (global : G) (target : Target) :=
    ∃ state, Compatible original role global state ∧ represented state target
  apply Compatible.coinduct targetObserve role transported ?_ global target ⟨state, compatible, representation⟩
  rintro global target ⟨state, compatible, represented⟩
  obtain ⟨head, shows, unique, covers⟩ := compatible.heads
  obtain ⟨map, other, observesOther, observed, next⟩ := exposes represented
  obtain rfl := functional shows observesOther
  exact ⟨head.map map, observed, by simpa only [Head.map_labels] using unique,
    covers.map map (fun proof => ⟨_, proof, next _⟩)⟩

end Mpst.Scoped.Async
