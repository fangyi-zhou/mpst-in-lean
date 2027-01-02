import Mpst.Scoped.Graph.ControlGraph
import Mpst.Scoped.Pruning.FinitePruning

namespace Mpst.Scoped.Control

variable {Role Label SortName State : Type}

namespace Node

def alternatives : Node Guard Label SortName State → List (Local.Alternative Label SortName State)
  | .end => []
  | .branch _ first rest _ => first :: rest

/-- A role can act immediately if it is an endpoint of this node's channel. -/
def involves (role : Role) : Node (Channel Role) Label SortName State → Prop
  | .end => False
  | .branch channel _ _ _ => role = channel.sender ∨ role = channel.receiver

instance [DecidableEq Role] (role : Role) (node : Node (Channel Role) Label SortName State) :
    Decidable (node.involves role) :=
  match node with
  | .end => inferInstanceAs (Decidable False)
  | .branch channel _ _ _ => inferInstanceAs (Decidable (role = channel.sender ∨ role = channel.receiver))

end Node

namespace Graph

variable (graph : Graph (Channel Role) Label SortName) (role : Role)

/-- A role occurs in the reachable behavior of one control state. -/
inductive ReachesRole : Fin graph.size → Prop where
  | here {state} : (graph.head state).involves role → ReachesRole state
  | later {state alternative} :
      alternative ∈ (graph.head state).alternatives →
      ReachesRole alternative.next → ReachesRole state

/-- There is a finite derivation of the role's next observable behavior.
An absent role may terminate locally even if the global behavior keeps cycling. -/
inductive HeadReady : Fin graph.size → Prop where
  | visible {state} : (graph.head state).involves role → HeadReady state
  | absent {state} : ¬ graph.ReachesRole role state → HeadReady state
  | hidden {state} : ¬ (graph.head state).involves role →
      (∀ alternative ∈ (graph.head state).alternatives, HeadReady alternative.next) → HeadReady state

section Decide

variable [DecidableEq Role]

private def absentCheck (candidate : Fin graph.size → Bool) (state : Fin graph.size) : Bool :=
  let node := graph.head state
  !decide (node.involves role) && node.alternatives.all (fun alternative => candidate alternative.next)

/-- Remove states involving the role and states with paths to those states.
The result includes loops in which the role never participates. -/
def absentStates : List (Fin graph.size) :=
  FinitePruning.stabilize (graph.absentCheck role) (List.finRange graph.size)

theorem mem_absentStates {state : Fin graph.size} :
    state ∈ graph.absentStates role ↔ ¬ graph.ReachesRole role state := by
  constructor
  · intro absent reaches
    induction reaches with
    | @here hereState involved =>
      have passes := FinitePruning.stabilize_passes (graph.absentCheck role) absent
      have skip : ¬ (graph.head hereState).involves role := by
        simpa [absentCheck] using (Bool.and_eq_true_iff.mp passes).1
      exact skip involved
    | later alternative reaches ih =>
      have passes := FinitePruning.stabilize_passes (graph.absentCheck role) absent
      have advances := (Bool.and_eq_true_iff.mp passes).2
      have next := List.all_eq_true.mp advances _ alternative
      exact ih (FinitePruning.member_eq_true.mp next)
  · intro absent
    apply FinitePruning.stabilize_preserves (graph.absentCheck role)
      (fun state => ¬ graph.ReachesRole role state) ?_ _ (fun s _ => List.mem_finRange s) state absent
    intro candidate included s skips
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, List.all_eq_true.mpr ?_⟩
    · simpa using (fun involved => skips (.here involved) : ¬ (graph.head s).involves role)
    · intro alternative present
      apply FinitePruning.member_eq_true.mpr (included _ ?_)
      intro reaches
      exact skips (.later present reaches)

private def blockedCheck (absent : List (Fin graph.size)) (candidate : Fin graph.size → Bool)
    (state : Fin graph.size) : Bool :=
  let node := graph.head state
  !FinitePruning.member absent state && !decide (node.involves role) &&
    node.alternatives.any (fun alternative => candidate alternative.next)

/-- A state is blocked when hidden choices can postpone the role's first
action indefinitely although the role participates in reachable behavior. -/
def blockedStates : List (Fin graph.size) :=
  let absent := graph.absentStates role
  FinitePruning.stabilize (graph.blockedCheck role absent) (List.finRange graph.size)

theorem mem_blockedStates {state : Fin graph.size} :
    state ∈ graph.blockedStates role ↔ ¬ graph.HeadReady role state := by
  constructor
  · intro blocked ready
    induction ready with
    | visible visible =>
      have passes := FinitePruning.stabilize_passes (graph.blockedCheck role (graph.absentStates role)) blocked
      have skips := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).2
      simp [decide_eq_true visible] at skips
    | absent absent =>
      have passes := FinitePruning.stabilize_passes (graph.blockedCheck role (graph.absentStates role)) blocked
      have reaches := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).1
      have present := FinitePruning.member_eq_true.mpr ((graph.mem_absentStates role).mpr absent)
      simp only [present, Bool.not_true, Bool.false_eq_true] at reaches
    | hidden _ next ih =>
      have passes := FinitePruning.stabilize_passes (graph.blockedCheck role (graph.absentStates role)) blocked
      obtain ⟨alternative, present, reaches⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp passes).2
      exact ih alternative present (FinitePruning.member_eq_true.mp reaches)
  · intro blocked
    apply FinitePruning.stabilize_preserves (graph.blockedCheck role (graph.absentStates role))
      (fun state => ¬ graph.HeadReady role state) ?_ _ (fun s _ => List.mem_finRange s) state blocked
    intro candidate included s delayed
    have invisible : ¬ (graph.head s).involves role := fun arrives => delayed (.visible arrives)
    have stillPresent : s ∉ graph.absentStates role := fun absent =>
      delayed (.absent ((graph.mem_absentStates role).mp absent))
    have noFiniteHead : ¬ ∀ alternative ∈ (graph.head s).alternatives, graph.HeadReady role alternative.next :=
      fun ready => delayed (.hidden invisible ready)
    obtain ⟨alternative, fails⟩ := Classical.not_forall.mp noFiniteHead
    have present : alternative ∈ (graph.head s).alternatives :=
      Classical.byContradiction (fun absent => fails (fun member => (absent member).elim))
    have unready : ¬ graph.HeadReady role alternative.next := fun ready => fails (fun _ => ready)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, List.any_eq_true.mpr ?_⟩
    · rw [Bool.not_eq_true', ← Bool.not_eq_true]
      exact fun member => stillPresent (FinitePruning.member_eq_true.mp member)
    · rw [Bool.not_eq_true', ← Bool.not_eq_true]
      exact fun found => invisible (of_decide_eq_true found)
    · exact ⟨alternative, present, FinitePruning.member_eq_true.mpr (included _ unready)⟩

end Decide
end Graph
end Mpst.Scoped.Control
