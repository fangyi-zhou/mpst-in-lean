import Mpst.Scoped.Async.Association.Receive.Context

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Local
open Scoped.Local.Async

private abbrev T := Tree (Fin 2) String Unit
private abbrev Act := Action (Fin 2) String Unit

private def recv (peer : Fin 2) (label : String) : Act := ⟨.receive, peer, label, []⟩

private def grant := recv 0 "Grant"
private def ready := recv 1 "Ready"

private def done : T := Tree.graft .end
private def input (action : Act) (next : T) : T :=
  Tree.graft (.choice .receive action.peer ⟨action.label, action.sorts, next⟩ [])

private theorem step (action : Act) (next : T) :
    ObservedStep Tree.observes .receive action.peer action.label action.sorts (input action next) next :=
  ⟨_, Tree.head_graft _, .choose List.mem_cons_self⟩

private theorem pruned_done {direction : Direction} {tree : T}
    (pruned : Prunes direction Tree.observes done tree) : Follows Tree.observes tree .end := by
  obtain ⟨head, sees, rule⟩ := pruned.heads
  rw [Tree.observes_functional sees (Tree.head_graft _)] at rule
  generalize root : tree.head = seen at rule
  cases rule
  exact (Follows.end_head Tree.observes_functional root).mpr rfl

private theorem pruned_input {direction : Direction} {action : Act} {next tree : T}
    (pruned : Prunes direction Tree.observes (input action next) tree) :
    ∃ after, ObservedStep Tree.observes .receive action.peer action.label action.sorts tree after ∧
      Prunes direction Tree.observes next after := by
  cases direction with
  | send => exact pruned.retained_step Tree.observes_functional (by decide) (step action next)
  | receive =>
    obtain ⟨alt, inMenu, after, moved, continuation⟩ :=
      pruned.selected_action Tree.observes_functional (Tree.head_graft _)
    obtain rfl := List.mem_singleton.mp inMenu
    exact ⟨after, moved, continuation⟩

private theorem path_of_two {direction : Direction} (first last : Act) {tree : T}
    (firstReceive : first.direction = .receive) (lastReceive : last.direction = .receive)
    (pruned : Prunes direction Tree.observes (input first (input last done)) tree) :
    Follows Tree.observes tree (.cons first (.cons last .end)) := by
  obtain ⟨_, begins, child⟩ := pruned_input pruned
  obtain ⟨_, ends, leaf⟩ := pruned_input child
  exact FollowTrace.prepend_path (trace := [first, last])
    (.cons (firstReceive.symm ▸ begins) (.cons (lastReceive.symm ▸ ends) .empty)) (pruned_done leaf)

private theorem anticipation :
    AsyncSubSubsort Eq Tree.observes Tree.observes (input grant (input ready done)) (input ready (input grant done)) := by
  intro _ leftPruning _ rightPruning
  refine ⟨_, _, path_of_two grant ready rfl rfl leftPruning, path_of_two ready grant rfl rfl rightPruning, ?_⟩
  apply RefinesSubsort.of_step Eq
  apply Refinement.SubsortRule.matchAction grant grant [ready] (.cons ready .end) .end
  · exact Action.Subsort.refl Eq (fun _ => rfl) grant
  · intro prior present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨rfl, by decide⟩
  · exact fun _ _ _ => Iff.rfl
  · exact RefinesSubsort.of_existing Eq (fun _ => rfl) (Refines.refl _)

/-- The original endpoint receives Ready first. After the optimized endpoint
consumes Grant, its continuation refines the original with Grant removed
from underneath Ready. -/
example :
    AsyncSubSubsort Eq Tree.observes Tree.observes (input ready done) (input ready done) := by
  have context : ReceiveContext Tree.observes 0 "Grant" [] (input ready (input grant done)) (input ready done) := by
    refine .earlier (fun _ => done) (by decide) (Tree.head_graft _) (Tree.head_graft _) ?_
    intro alt present
    obtain rfl := List.mem_singleton.mp present
    exact .consume (step grant done)
  exact context.residual_subtype _ _ _ _ Tree.observes_functional Tree.observes_functional
    (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
    anticipation trivial (Tree.head_graft _) (by simp) List.mem_cons_self rfl

end Mpst.Examples.AsyncAssociation
