import Mpst.Scoped.Async.Association.Definition
import Mpst.Scoped.Async.Association.Projection.DeterministicMerge
import Mpst.Scoped.Graph.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Head)
open Local.Async (Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {accepts : List SortName → List SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName

/-- The local tree of a balanced global type with distinct branch labels
has distinct labels at every reachable head. A visible choice inherits the
global labels. A hidden choice inherits determinism from its full merge.
A pending interaction invisible to the role decreases its participant depth. -/
theorem Projects.distinct_labels (reflexive : ∀ sorts, accepts sorts sorts)
    {role : Fin n} {global : R} {queue : Q} {endpoint : T}
    (projected : Projects Tree.observes role global queue endpoint)
    (distinct : global.distinctLabels) (balanced : BalancedWith accepts global) :
    endpoint.DistinctLabels := by
  let valid (tree : T) :=
    tree.DistinctLabels ∨ ∃ global queue, Projects Tree.observes role global queue tree ∧
      global.distinctLabels ∧ BalancedWith accepts global
  let verified (tree : T) := (tree.head.alternatives.map Alternative.label).Nodup ∧
    ∀ alt ∈ tree.head.alternatives, valid alt.next
  have fromDeterministic {tree : T} (known : tree.DistinctLabels) : verified tree :=
    ⟨(known.heads rfl).1, fun alt present => .inl ((known.heads rfl).2 alt present)⟩
  have fromEnd {tree : T} (ended : Tree.observes tree .end) : verified tree := by
    change tree.head = _ at ended
    unfold verified
    rw [ended]
    simp [Head.alternatives]
  have inspect (bound : Nat) {global : R} {queue : Q} {tree : T}
      (projected : Projects Tree.observes role global queue tree)
      (distinct : global.distinctLabels) (balanced : BalancedWith accepts global)
      (defined : participantDepth role global = some bound) : verified tree := by
    induction bound using Nat.strongRecOn generalizing global queue tree with
    | ind bound smaller =>
      obtain ⟨_, _, head, exposed, projection⟩ := projected.heads
      have unique := exposed.distinctLabels distinct
      have skipPending {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
          {next : R} {tail : Q}
          (exposed : Term.Exposes global (.branch (.pending channel 0) label sorts next .nil))
          (unique : (.branch (.pending channel 0) label sorts next .nil : R).distinctLabels)
          (otherReceiver : role ≠ channel.receiver)
          (child : Projects Tree.observes role next tail tree) : verified tree := by
        by_cases inactive : hasActingParticipant role next = false
        · exact fromEnd (child.heads.1 inactive)
        · have present : hasParticipant role next = true := by
            rw [hasParticipant_split]
            simp [Bool.eq_true_of_ne_false inactive]
          obtain ⟨headDepth, headDefined, upper⟩ := participantDepth_exposes role exposed bound defined
          obtain ⟨nextDepth, nextDefined, earlier⟩ :=
            participantDepth_pending_child otherReceiver present headDefined
          have childDistinct := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp unique).1).2
          exact smaller nextDepth (Nat.lt_of_lt_of_le earlier upper) child childDistinct
            (balanced.exposed_pending_child exposed) nextDefined
      cases projection with
      | «end» visible => exact fromEnd visible
      | readyActive _ visible order paired =>
        change tree.head = _ at visible
        unfold verified
        rw [visible]
        have ⟨head, tail⟩ := Bool.and_eq_true_iff.mp unique
        have ⟨labels, first⟩ := Bool.and_eq_true_iff.mp head
        refine ⟨(order.map Alternative.label).nodup_iff.mpr (paired.labels.symm ▸ of_decide_eq_true labels), ?_⟩
        intro alt member
        obtain ⟨child, index, selected, nextProjection⟩ := MenuMatches.at_alternative paired (order.mem_iff.mp member)
        exact .inr ⟨child, _, nextProjection, selected.distinctLabels (Bool.and_eq_true_iff.mpr ⟨first, tail⟩),
          balanced.exposed_ready_child reflexive exposed selected⟩
      | readyHidden _ _ _ merged =>
        exact fromDeterministic merged.distinct_trees.1
      | pendingSender sender _ child =>
        exact skipPending exposed unique
          (fun receiver => ‹Channel (Fin n)›.distinct (sender.symm.trans receiver)) child
      | pendingReceiver _ visible child =>
        change tree.head = _ at visible
        unfold verified
        rw [visible]
        refine ⟨by simp [Head.alternatives], ?_⟩
        intro alt member
        obtain rfl := List.mem_singleton.mp member
        have childDistinct := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp unique).1).2
        exact .inr ⟨_, _, child, childDistinct, balanced.exposed_pending_child exposed⟩
      | pendingHidden _ receiver child =>
        exact skipPending exposed unique receiver child
  apply Tree.DistinctLabels.coinduct valid ?_ endpoint (.inr ⟨global, queue, projected, distinct, balanced⟩)
  rintro tree (known | ⟨global, queue, projected, labels, balanced⟩)
  · exact fromDeterministic known
  · by_cases inactive : hasActingParticipant role global = false
    · exact fromEnd (projected.heads.1 inactive)
    · have present : hasParticipant role global = true := by
        rw [hasParticipant_split]
        simp [Bool.eq_true_of_ne_false inactive]
      obtain ⟨bound, defined⟩ := balanced .empty role present
      exact inspect bound projected labels balanced defined

end Mpst.Scoped.Async.Association
