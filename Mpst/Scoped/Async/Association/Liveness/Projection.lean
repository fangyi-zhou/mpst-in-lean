import Mpst.Scoped.Async.Association.Initial
import Mpst.Scoped.Async.Association.Liveness.Definition
import Mpst.Scoped.Async.Association.Context.Properties
import Mpst.Scoped.Subtyping.SyncRefutation

namespace Mpst.Scoped.Async.Association

open Local (Alternative)

open Local.Async (AsyncSubSubsort SyncSubSubsort Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]

local notation "R" => State (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Context" => TypingContext n Label SortName T
local notation "Msg" => Label × List SortName

/-- Journal projection gives a safe and live context. Each participating role
has its projected tree and sender queue, and any extra entries are idle. -/
theorem projected_context_safe_live {subsort : SortName → SortName → Prop}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {global : R} {context : Context} {queues : Cfsm.Queues n Msg}
    (projected : ∀ role, hasParticipant role global = true →
      ∃ queue tree, context role = some (queue, tree) ∧ Projects Tree.observes role global queue tree)
    (idle : IdleOutside Tree.observes global context)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ContextSafe (subsort := subsort) (observe := Tree.observes) context ∧
      ContextLive (subsort := subsort) (observe := Tree.observes) context := by
  have validAt {role : Fin n} {source : T}
      (present : context.endpoint role = some source) : source.DistinctLabels := by
    by_cases active : hasParticipant role global = true
    · obtain ⟨queue, tree, found, projection⟩ := projected role active
      have same : tree = source := by simpa [TypingContext.endpoint, found] using present
      exact same ▸ projection.distinct_labels (ListRelated.refl reflexive) distinct balanced
    · cases found : context role with
      | none => simp [TypingContext.endpoint, found] at present
      | some entry =>
        have same : entry.2 = source := by simpa [TypingContext.endpoint, found] using present
        have ended := (idle role (Bool.eq_false_iff.mpr active) entry found).2
        exact Tree.DistinctLabels.of_head (same ▸ ended) (by simp [Local.Head.alternatives])
          (by simp [Local.Head.alternatives])
  have progress (tree : T) (valid : tree.DistinctLabels) :
      ∃ head, Tree.observes tree head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, alt.next.DistinctLabels := by
    exact ⟨tree.head, rfl, valid.heads rfl⟩
  have reflexiveTree (tree : T) : Local.SyncSub Tree.observes Tree.observes tree tree :=
    (Local.HalfSub.refl (invariant := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) trivial).sync
  have structural : StructurallyAssociated (subsort := subsort) (observe := Tree.observes) global context := by
    intro role active
    obtain ⟨queue, tree, found, projection⟩ := projected role active
    exact ⟨tree, queue, tree, by simp [TypingContext.endpoint, found], projection,
      SyncSubSubsort.of_sync subsort reflexive (reflexiveTree tree)⟩
  have associated : AssociatedContext subsort Tree.observes Tree.observes global context := by
    refine ⟨?_, idle⟩
    intro role active
    obtain ⟨queue, tree, found, projection⟩ := projected role active
    exact ⟨(queue, tree), queue, tree, found, projection, SenderQueueSubtype.refl subsort reflexive queue,
      AsyncSubSubsort.of_existing subsort reflexive
        ((reflexiveTree tree).async Tree.observes_functional Tree.observes_functional)⟩
  exact ⟨associated.safe reflexive transitive Tree.observes_functional progress validAt distinct balanced fifo,
    structural.context_live reflexive transitive Tree.observes_functional progress validAt associated distinct balanced fifo⟩

theorem projected_context_live {subsort : SortName → SortName → Prop}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {global : R} {context : Context} {queues : Cfsm.Queues n Msg}
    (projected : ∀ role, hasParticipant role global = true →
      ∃ queue tree, context role = some (queue, tree) ∧ Projects Tree.observes role global queue tree)
    (idle : IdleOutside Tree.observes global context)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues) :
    ContextLive (subsort := subsort) (observe := Tree.observes) context :=
  (projected_context_safe_live reflexive transitive projected idle distinct balanced fifo).2

/-- Collect validated endpoints into a single invariant closed under observations. -/
theorem validated_endpoints_observations {endpoints : Endpoints n Label SortName}
    (valid : ∀ role, (endpoints role).guarded ∧ (endpoints role).distinctLabels) :
    ∃ invariant : Endpoint n Label SortName → Prop,
      (∀ role, invariant (endpoints role)) ∧ ∀ source, invariant source →
        ∃ head, Local.observes source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
          ∀ alt ∈ head.alternatives, invariant alt.next := by
  let validators (role : Fin n) :=
    Local.validated_observations (valid role).1 (valid role).2
  let invariant (endpoint : Endpoint n Label SortName) : Prop := ∃ role, (validators role).choose endpoint
  refine ⟨invariant, fun role => ⟨role, (validators role).choose_spec.1⟩, ?_⟩
  rintro source ⟨role, accepted⟩
  obtain ⟨head, seen, labels, next⟩ := (validators role).choose_spec.2 source accepted
  exact ⟨head, seen, labels, fun alt present => ⟨role, next alt present⟩⟩

variable [DecidableEq SortName]

/-- Every fair execution of the executable full projections of a
well-formed source protocol consumes queued messages and serves waiting
inputs. The result permits ground payload subsorting. -/
theorem initial_projections_live {subsort : SortName → SortName → Prop}
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {protocol : Scoped.Global (Fin n) Label SortName 0} {endpoints : Endpoints n Label SortName}
    (wellFormed : RuntimeWellFormedWith (PayloadSubsort subsort) (initial protocol))
    (projected : ∀ role, Global.projectFull role protocol = some (endpoints role)) :
    ContextLive (subsort := subsort) (observe := Local.observes) (fun role => some ([], endpoints role)) := by
  obtain ⟨valid, endpointsValid, progress⟩ :=
    validated_endpoints_observations (endpoints := endpoints) (fun role =>
      ⟨Global.projectFull_guarded (projected role), Global.projectFull_distinctLabels (projected role)⟩)
  let context : TypingContext n Label SortName _ := fun role => some ([], endpoints role)
  have initial {role : Fin n} {source : Endpoint n Label SortName}
      (present : TypingContext.endpoint context role = some source) :
      valid source := by
    have same : endpoints role = source := Option.some.inj present
    exact same ▸ endpointsValid role
  exact StructurallyAssociated.context_live reflexive transitive Local.observes_functional progress initial
    (structurallyAssociated_initial_projections reflexive projected) (associated_initial_projections reflexive projected)
    wellFormed.distinct wellFormed.balanced.1 (initial_projects_queues protocol)

end Mpst.Scoped.Async.Association
