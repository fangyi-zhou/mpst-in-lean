import Mpst.Scoped.AsyncAssociationProjectionLiveness
import Mpst.Scoped.AsyncAssociationReceiveProjection

namespace Mpst.Examples.AsyncAssociation

open Scoped
open Scoped.Async (Phase State)
open Scoped.Async.Association

private abbrev Runtime := State (Fin 3) String Unit 0
private abbrev Endpoint := Local (Fin 3) String Unit 0

private def control : Channel (Fin 3) := ⟨0, 1, by decide⟩
private def data : Channel (Fin 3) := ⟨0, 2, by decide⟩

private def source : Runtime :=
  .branch (.ready control) "Control" [] .end .nil

private def sending : Endpoint :=
  .branch (.send, 1) "Control" [] .end .nil

private theorem end_visible : Local.observes (.end : Endpoint) .end :=
  ⟨.end, .end, rfl⟩

example : Projects Local.observes 0 source [] sending := by
  refine Projects.of_head ?_ (fun _ => rfl) .branch
    (.readyActive (.readySend rfl) ⟨_, .branch, rfl⟩ (.refl _) (.cons (.terminated end_visible) .nil))
  intro off
  contradiction

/-- A sender of two en-route messages has finished its local actions.
Its queue may list the messages in either order because they have distinct recipients. -/
private theorem two_pending_projection : Projects Local.observes 0
    (.branch (.pending control 0) "Control" []
      (.branch (.pending data 0) "Data" [] .end .nil) .nil)
    [(2, ("Data", [])), (1, ("Control", []))] (.end : Endpoint) := by
  refine Projects.of_head (fun _ => end_visible) (by decide) .branch
    (.pendingSender rfl (.swap (by decide)) ?_)
  exact Projects.of_head (fun _ => end_visible) (by decide) .branch
    (.pendingSender rfl .refl (.terminated end_visible))

/-- Receiving on the second channel keeps the sender's first FIFO and
its terminated endpoint, even when the sender queue lists data first. -/
example : Projects Local.observes 0
    (.branch (.pending control 0) "Control" [] .end .nil)
    [(1, ("Control", []))] (.end : Endpoint) := by
  let message : Communication (Fin 3) String Unit := ⟨0, 2, by decide, "Data", []⟩
  have step : Step (depth := 0) ⟨.receive, message⟩
      (.branch (.pending control 0) "Control" [] (.branch (.pending data 0) "Data" [] .end .nil) .nil)
      (.branch (.pending control 0) "Control" [] .end .nil) :=
    .underPending (.inr (by decide)) .receive
  exact two_pending_projection.receive_other step rfl (by decide)

private def choosePeer : Channel (Fin 4) := ⟨0, 1, by decide⟩
private def forwardPeer : Channel (Fin 4) := ⟨1, 2, by decide⟩
private def closeRing : Channel (Fin 4) := ⟨2, 0, by decide⟩

private def loopBranch (label : String) : Scoped.Global (Fin 4) String Unit 1 :=
  .branch forwardPeer label [] (.branch closeRing "Done" [] (.var 0) .nil) .nil

private def ring : Scoped.Global (Fin 4) String Unit 0 :=
  .mu (.branch choosePeer "Left" [] (loopBranch "Left") (.cons "Right" [] (loopBranch "Right") .nil))

/-- Role 2 merges the two branches of a hidden choice in each iteration.
Role 3 gets an idle context entry. -/
example : ∃ endpoints : Scoped.Async.Endpoints 4 String Unit,
    (∀ role, Global.projectFull role ring = some (endpoints role)) ∧
    AssociatedContext Eq Local.observes Local.Async.Tree.observes (Scoped.Async.initial ring)
      (fun role => some ([], endpoints role)) := by
  have succeeds : ∀ role, (Global.projectFull role ring).isSome := by native_decide
  have computed (role : Fin 4) := Option.isSome_iff_exists.mp (succeeds role)
  exact ⟨fun role => (computed role).choose, fun role => (computed role).choose_spec,
    associated_initial_projections (fun _ => rfl) (fun role => (computed role).choose_spec)⟩

private def twoSends : Scoped.Global (Fin 3) String Unit 0 :=
  .branch control "Control" [] (.branch data "Data" [] .end .nil) .nil

/-- The fair-liveness theorem applies to computed projections, including
the sender that can enqueue both messages before either receive. -/
example : ∃ endpoints : Scoped.Async.Endpoints 3 String Unit,
    (∀ role, Global.projectFull role twoSends = some (endpoints role)) ∧
    ContextLive (subsort := Eq) (observe := Local.observes) (fun role => some ([], endpoints role)) := by
  have succeeds : ∀ role, (Global.projectFull role twoSends).isSome := by native_decide
  have computed (role : Fin 3) := Option.isSome_iff_exists.mp (succeeds role)
  have finite : FiniteRuntime (Scoped.Async.initial twoSends) := .ready (.ready .end .nil) .nil
  have wellFormed : RuntimeWellFormedWith (PayloadSubsort Eq) (Scoped.Async.initial twoSends) :=
    ⟨by decide, by decide, balancedPlusWith_initial_iff.mpr finite.balancedWith⟩
  exact ⟨fun role => (computed role).choose, fun role => (computed role).choose_spec,
    initial_projections_live (fun _ => rfl) (fun first second => first.trans second) wellFormed
      (fun role => (computed role).choose_spec)⟩

end Mpst.Examples.AsyncAssociation
