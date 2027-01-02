import Mpst.Scoped.Async.Association.Inversion
import Mpst.Scoped.Async.Association.Projection.Labels
import Mpst.Scoped.Async.Pruning.Avoiding

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative FullMerge Head MergeHeads Observe)
open Local.Async (Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]

local notation "R" => State (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))

private inductive PeerSafeCandidate (accepts : List SortName → List SortName → Prop) (role : Fin n) : T → Prop where
  | projected : Projects Tree.observes role global queue tree → BalancedWith accepts global →
      PeerSafeCandidate accepts role tree
  | merged : FullMerge Tree.observes operands tree →
      (∀ member ∈ operands, PeerSafeCandidate accepts role member) → PeerSafeCandidate accepts role tree

private def PeerSafeHead (role : Fin n) (valid : T → Prop) (tree : T) : Prop :=
  Local.Async.Head.avoids tree.head (fun _ peer => peer = role) ∧
    ∀ alt ∈ tree.head.alternatives, valid alt.next

omit [DecidableEq Label] in
private theorem peerSafeEnd {role : Fin n} {valid : T → Prop} {tree : T} (seen : Tree.observes tree .end) :
    PeerSafeHead role valid tree := by
  change tree.head = _ at seen
  simp [PeerSafeHead, seen, Head.alternatives, Local.Async.Head.avoids]

private theorem peerSafeMerge {accepts : List SortName → List SortName → Prop} {role : Fin n}
    {operands : List T} {tree : T} (merged : FullMerge Tree.observes operands tree)
    (operandsSafe : ∀ operand ∈ operands, PeerSafeHead role (PeerSafeCandidate accepts role) operand) :
    PeerSafeHead role (PeerSafeCandidate accepts role) tree := by
  obtain ⟨nonempty, heads, root, visible, result, grouped⟩ := merged.heads
  cases root with
  | «end» => exact peerSafeEnd result
  | choice direction other first rest =>
    obtain ⟨operand, member⟩ := List.exists_mem_of_ne_nil operands nonempty
    obtain ⟨firstOperand, restOperand, shape, _⟩ := grouped.2.1 (heads operand) (List.mem_map_of_mem member)
    change tree.head = _ at result
    unfold PeerSafeHead
    rw [result]
    refine ⟨?_, ?_⟩
    · have safe := (operandsSafe operand member).1
      have shown : operand.head = heads operand := visible operand member
      rw [shown, shape] at safe
      exact safe
    · intro alt inResult
      have submerge := (grouped.2.2.2.2 alt inResult).2.2
      refine .merged submerge ?_
      intro continuation inside
      obtain ⟨contributor, belongs, rfl⟩ := List.mem_map.mp inside
      obtain ⟨head, appears, offered, _⟩ := MergeHeads.mem_contributors_iff.mp belongs
      obtain ⟨origin, operandMember, rfl⟩ := List.mem_map.mp appears
      have children := (operandsSafe origin operandMember).2
      exact children contributor ((visible origin operandMember).symm ▸ offered)

/-- Every action of a balanced global projection addresses a different
role, including after a hidden choice has been merged. -/
theorem Projects.avoids_self {accepts : List SortName → List SortName → Prop}
    (reflexive : ∀ sorts, accepts sorts sorts) {role : Fin n} {global : R} {queue : Q} {endpoint : T}
    (projected : Projects Tree.observes role global queue endpoint) (balanced : BalancedWith accepts global) :
    endpoint.Avoids (fun _ peer => peer = role) := by
  have inspect (bound : Nat) {global : R} {queue : Q} {tree : T}
      (projected : Projects Tree.observes role global queue tree) (balanced : BalancedWith accepts global)
      (defined : participantDepth role global = some bound) :
      PeerSafeHead role (PeerSafeCandidate accepts role) tree := by
    induction bound using Nat.strongRecOn generalizing global queue tree with
    | ind bound smaller =>
      obtain ⟨_, _, head, exposed, atHead⟩ := projected.heads
      have skipPending {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
          {next : R} {tail : Q}
          (pending : Term.Exposes global (.branch (.pending channel 0) label sorts next .nil))
          (otherReceiver : role ≠ channel.receiver)
          (child : Projects Tree.observes role next tail tree) :
          PeerSafeHead role (PeerSafeCandidate accepts role) tree := by
        by_cases inactive : hasActingParticipant role next = false
        · exact peerSafeEnd (child.heads.1 inactive)
        · have present : hasParticipant role next = true := by
            rw [hasParticipant_split]
            simp [Bool.eq_true_of_ne_false inactive]
          obtain ⟨headDepth, headDefined, upper⟩ := participantDepth_exposes role pending bound defined
          obtain ⟨nextDepth, nextDefined, earlier⟩ := participantDepth_pending_child otherReceiver present headDefined
          exact smaller nextDepth (Nat.lt_of_lt_of_le earlier upper) child
            (balanced.exposed_pending_child pending) nextDefined
      cases atHead with
      | «end» visible => exact peerSafeEnd visible
      | readyActive participant visible order paired =>
        change tree.head = _ at visible
        unfold PeerSafeHead
        rw [visible]
        refine ⟨?_, ?_⟩
        · cases participant with
          | readySend sender => exact fun same => ‹Channel (Fin n)›.distinct (sender.symm.trans same.symm)
          | readyReceive receiver => exact fun same => ‹Channel (Fin n)›.distinct (same.trans receiver)
        · intro alt offered
          obtain ⟨child, _, selected, next⟩ := MenuMatches.at_alternative paired (order.mem_iff.mp offered)
          exact .projected next (balanced.exposed_ready_child reflexive exposed selected)
      | readyHidden otherSender otherReceiver paired merged =>
        apply peerSafeMerge merged
        intro operand member
        obtain ⟨alt, offered, rfl⟩ := List.mem_map.mp member
        obtain ⟨child, _, selected, next⟩ := MenuMatches.at_alternative paired offered
        by_cases inactive : hasActingParticipant role child = false
        · exact peerSafeEnd (next.heads.1 inactive)
        · have present : hasParticipant role child = true := by
            rw [hasParticipant_split]
            simp [Bool.eq_true_of_ne_false inactive]
          obtain ⟨headDepth, headDefined, upper⟩ := participantDepth_exposes role exposed bound defined
          obtain ⟨nextDepth, nextDefined, earlier⟩ :=
            participantDepth_ready_child otherSender otherReceiver present selected headDefined
          exact smaller nextDepth (Nat.lt_of_lt_of_le earlier upper) next
            (balanced.exposed_ready_child reflexive exposed selected) nextDefined
      | pendingSender sender _ child =>
        exact skipPending exposed (fun receiver => ‹Channel (Fin n)›.distinct (sender.symm.trans receiver)) child
      | pendingReceiver receiver visible child =>
        change tree.head = _ at visible
        unfold PeerSafeHead
        rw [visible]
        refine ⟨fun same => ‹Channel (Fin n)›.distinct (same.trans receiver), ?_⟩
        intro alt member
        obtain rfl := List.mem_singleton.mp member
        exact .projected child (balanced.exposed_pending_child exposed)
      | pendingHidden _ receiver child => exact skipPending exposed receiver child
  apply Tree.Avoids.coinduct (fun _ peer => peer = role) (PeerSafeCandidate accepts role) ?_ endpoint
    (.projected projected balanced)
  intro tree candidate
  induction candidate with
  | @projected global queue tree projection balanced =>
    by_cases inactive : hasActingParticipant role global = false
    · exact peerSafeEnd (projection.heads.1 inactive)
    · have present : hasParticipant role global = true := by
        rw [hasParticipant_split]
        simp [Bool.eq_true_of_ne_false inactive]
      obtain ⟨bound, defined⟩ := balanced .empty role present
      exact inspect bound projection balanced defined
  | merged merged _ ih => exact peerSafeMerge merged ih

omit [DecidableEq Label] in
/-- A subtype's exposed peer also occurs on a reference path. -/
theorem _root_.Mpst.Scoped.Local.Async.AsyncSubSubsort.observed_peer_ne
    {Endpoint : Type} {subsort : SortName → SortName → Prop}
    {observe : Observe (Fin n) Label SortName Endpoint} (functional : observe.Functional)
    {source next : Endpoint} {reference : T} {role peer : Fin n} {direction : Direction} {label : Label}
    {sorts : List SortName} (typed : Local.Async.AsyncSubSubsort subsort observe Tree.observes source reference)
    (action : Local.ObservedStep observe direction peer label sorts source next)
    (avoids : reference.Avoids (fun _ peer => peer = role))
    (leftPrunable : ∃ tree, Local.Async.Prunes .send observe source tree) : peer ≠ role := by
  intro self
  obtain ⟨left, leftPrunes⟩ := leftPrunable
  have progress (tree : T) (_ : True) : ∃ head, Tree.observes tree head ∧ ∀ alt ∈ head.alternatives, True :=
    ⟨tree.head, rfl, fun _ _ => trivial⟩
  obtain ⟨right, rightPrunes⟩ := Local.Async.Prunes.exists_of_progress progress .receive (state := reference) trivial
  obtain ⟨p, q, followsP, followsQ, refined⟩ := typed left leftPrunes right rightPrunes
  obtain ⟨_, exposed, localStep⟩ := action
  cases localStep with
  | choose available =>
    obtain ⟨alt, _, _, rfl, _⟩ := (leftPrunes.source_path followsP).choice_head functional exposed
    obtain ⟨index, matched, atIndex, _, samePeer⟩ := (refined.sameActions subsort direction peer).mp
      ⟨0, ⟨direction, peer, alt.label, alt.sorts⟩, rfl, rfl, rfl⟩
    exact (rightPrunes.source_path followsQ).avoids avoids ⟨index, matched, atIndex, samePeer.trans self⟩

end Mpst.Scoped.Async.Association
