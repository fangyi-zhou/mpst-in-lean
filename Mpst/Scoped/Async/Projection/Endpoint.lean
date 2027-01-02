import Mpst.Scoped.Async.Projection.Queue
import Mpst.Scoped.Async.Participation
import Mpst.Scoped.Syntax.LocalHead

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => State (Fin n) Label SortName 0
local notation "GS" => Alternatives (Fin n) Label SortName 0
local notation "L" => Endpoint n Label SortName
local notation "LS" => Branches (Direction × Fin n) Label SortName 0

section BranchProjection

variable {SourceGuard TargetGuard : Type} {depth : Nat}

local notation "Source" => Term SourceGuard Label SortName depth
local notation "Target" => Term TargetGuard Label SortName depth
local notation "Sources" => Branches SourceGuard Label SortName depth
local notation "Targets" => Branches TargetGuard Label SortName depth

/-- Position-wise correspondence of branch labels, payloads, and residual types. -/
inductive BranchProjection (projects : Source → Target → Prop) : Sources → Targets → Prop where
  | nil : BranchProjection projects .nil .nil
  | cons :
      projects global localType → BranchProjection projects globalRest localRest →
      BranchProjection projects (.cons label sorts global globalRest) (.cons label sorts localType localRest)

theorem BranchProjection.mono {left right : Source → Target → Prop}
    (included : ∀ {global localType}, left global localType → right global localType)
    {global : Sources} {localTypes : Targets} (projected : BranchProjection left global localTypes) :
    BranchProjection right global localTypes := by
  induction projected with
  | nil => exact .nil
  | cons head _ ih => exact .cons (included head) ih

theorem BranchProjection.labels {projects : Source → Target → Prop} {global : Sources} {localTypes : Targets}
    (projected : BranchProjection projects global localTypes) :
    global.labels = localTypes.labels := by
  induction projected with
  | nil => rfl
  | cons _ _ ih => simp [Branches.labels, ih]

theorem BranchProjection.symm {projects : Source → Target → Prop} {global : Sources} {localTypes : Targets}
    (projected : BranchProjection projects global localTypes) :
    BranchProjection (fun target source => projects source target) localTypes global := by
  induction projected with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

theorem BranchProjection.selection {projects : Source → Target → Prop} {global : Sources} {localTypes : Targets}
    {label : Label} {sorts : List SortName} {next : Source}
    (projected : BranchProjection projects global localTypes) (selected : global.Selects label sorts next) :
    ∃ localNext, localTypes.Selects label sorts localNext ∧ projects next localNext := by
  induction projected with
  | nil => cases selected
  | cons head _ ih =>
    cases selected with
    | here => exact ⟨_, .here, head⟩
    | there selected =>
      obtain ⟨_, moved, remains⟩ := ih selected
      exact ⟨_, .there moved, remains⟩

end BranchProjection

theorem BranchProjection.at {projects : G → L → Prop} {global : GS} {localTypes : LS}
    {label : Label} {sorts : List SortName} {next : G} {index : Nat}
    (projected : BranchProjection projects global localTypes) (selected : At label sorts next index global) :
    ∃ localNext, Branches.Selects label sorts localNext localTypes ∧ projects next localNext := by
  induction projected generalizing index with
  | nil => cases selected
  | cons head _ ih =>
    cases selected with
    | here => exact ⟨_, .here, head⟩
    | there pos =>
      obtain ⟨after, selected, residual⟩ := ih pos
      exact ⟨after, .there selected, residual⟩

theorem BranchProjection.selects {projects : G → L → Prop} {global : GS} {localTypes : LS}
    {label : Label} {sorts : List SortName} {next : L}
    (projected : BranchProjection projects global localTypes)
    (selected : Branches.Selects label sorts next localTypes) :
    ∃ index globalNext, At label sorts globalNext index global ∧ projects globalNext next := by
  induction projected with
  | nil => cases selected
  | cons head _ ih =>
    cases selected with
    | here => exact ⟨0, _, .here, head⟩
    | there sel =>
      obtain ⟨index, after, selected, residual⟩ := ih sel
      exact ⟨index + 1, after, .there selected, residual⟩

/-- A finite derivation of a role's next observable choice. Silent global
prefixes are traversed inductively. Once an action is exposed, the relation
parameter governs the corresponding continuations. -/
inductive HeadProjection (role : Fin n) (projects : G → L → Prop) : G → L → Prop where
  | absent :
      ¬ Participates role global → HeadProjection role projects global .end
  | unfold :
      HeadProjection role projects body.unfold head → HeadProjection role projects (.mu body) head
  | readySend :
      role = channel.sender →
      (label :: rest.labels).Nodup →
      BranchProjection projects (.cons label sorts first rest) (.cons label sorts localFirst localRest) →
      HeadProjection role projects (.branch (.ready channel) label sorts first rest)
        (.branch (.send, channel.receiver) label sorts localFirst localRest)
  | readyReceive :
      role = channel.receiver →
      (label :: rest.labels).Nodup →
      BranchProjection projects (.cons label sorts first rest) (.cons label sorts localFirst localRest) →
      HeadProjection role projects (.branch (.ready channel) label sorts first rest)
        (.branch (.receive, channel.sender) label sorts localFirst localRest)
  | readyHidden :
      role ≠ channel.sender → role ≠ channel.receiver →
      (∀ {label sorts next index}, At label sorts next index (.cons firstLabel firstSorts first rest) →
        HeadProjection role projects next head) →
      HeadProjection role projects (.branch (.ready channel) firstLabel firstSorts first rest) head
  | pendingReceive :
      role = channel.receiver →
      (label :: rest.labels).Nodup →
      BranchProjection projects (.cons label sorts first rest) (.cons label sorts localFirst localRest) →
      HeadProjection role projects (.branch (.pending channel selected) label sorts first rest)
        (.branch (.receive, channel.sender) label sorts localFirst localRest)
  | pendingHidden :
      role ≠ channel.receiver →
      At picked payloads next selected (.cons label sorts first rest) →
      HeadProjection role projects next head →
      HeadProjection role projects (.branch (.pending channel selected) label sorts first rest) head

theorem HeadProjection.mono {role : Fin n} {left right : G → L → Prop}
    (included : ∀ {global localType}, left global localType → right global localType)
    {global : G} {head : L} (projected : HeadProjection role left global head) :
    HeadProjection role right global head := by
  induction projected with
  | absent invisible => exact .absent invisible
  | unfold _ ih => exact .unfold ih
  | readySend sender distinct branches => exact .readySend sender distinct (branches.mono included)
  | readyReceive receiver distinct branches => exact .readyReceive receiver distinct (branches.mono included)
  | readyHidden sender receiver _ ih => exact .readyHidden sender receiver ih
  | pendingReceive receiver distinct branches => exact .pendingReceive receiver distinct (branches.mono included)
  | pendingHidden receiver selected _ ih => exact .pendingHidden receiver selected ih

/-- Project a runtime global type onto one endpoint. The inactive alternatives
of a pending choice remain part of the receiver's offer. Every other endpoint
sees only the selected continuation. -/
def Projects (role : Fin n) (global : G) (localType : L) : Prop :=
  ∃ head, Local.Exposes localType head ∧ HeadProjection role (Projects role) global head
coinductive_fixpoint monotonicity by
  intro left right included global localType projected
  obtain ⟨head, exposed, projectHead⟩ := projected
  exact ⟨head, exposed, projectHead.mono (fun evidence => included _ _ evidence)⟩

theorem Projects.exposes {role : Fin n} {global : G} {localType : L}
    (projected : Projects role global localType) :
    ∃ head, Local.Exposes localType head ∧ HeadProjection role (Projects role) global head :=
  Projects.eq_1 role global localType ▸ projected

theorem HeadProjection.projects {role : Fin n} {global : G} {localType head : L}
    (projected : HeadProjection role (Projects role) global head)
    (exposed : Local.Exposes localType head) : Projects role global localType :=
  (Projects.eq_1 role global localType).symm ▸ ⟨head, exposed, projected⟩

private def DistinctHeadLabels : L → Prop
  | .branch _ label _ _ rest => (label :: rest.labels).Nodup
  | _ => True

private theorem HeadProjection.distinctHeadLabels {role : Fin n} {projects : G → L → Prop}
    {global : G} {head : L} (projected : HeadProjection role projects global head) :
    DistinctHeadLabels head := by
  induction projected with
  | absent => trivial
  | unfold _ ih => exact ih
  | readySend _ distinct branches | readyReceive _ distinct branches | pendingReceive _ distinct branches =>
    have sameLabels := branches.labels
    unfold Branches.labels at sameLabels
    simpa only [DistinctHeadLabels, ← sameLabels] using distinct
  | readyHidden _ _ _ ih => exact ih .here
  | pendingHidden _ _ _ ih => exact ih

theorem HeadProjection.branch_labels {role : Fin n} {projects : G → L → Prop}
    {global : G} {direction : Direction} {peer : Fin n} {label : Label} {sorts : List SortName}
    {first : L} {rest : LS}
    (projected : HeadProjection role projects global (.branch (direction, peer) label sorts first rest)) :
    (label :: rest.labels).Nodup :=
  projected.distinctHeadLabels

theorem Projects.deterministic {role : Fin n} {global : G} {localType first second : L}
    {event : FifoEvent n Label SortName}
    (projected : Projects role global localType)
    (left : EndpointStep event localType first) (right : EndpointStep event localType second) :
    first = second := by
  obtain ⟨head, exposed, projected⟩ := projected.exposes
  have distinct := projected.distinctHeadLabels
  have leftHead := exposed.step_iff.mp left
  have rightHead := exposed.step_iff.mp right
  cases leftHead with
  | select firstChoice =>
    cases rightHead with
    | select secondChoice => exact firstChoice.unique secondChoice distinct

/-- A residual global term represents one endpoint configuration when it
accounts for both every endpoint's current offer and all messages in flight. -/
def ProjectsConfiguration (global : G) (localState : Configuration n Label SortName) : Prop :=
  (∀ role, Projects role global (localState.endpoints role)) ∧ QueueProjection global localState.queues

end Mpst.Scoped.Async
