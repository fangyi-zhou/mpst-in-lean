import Mpst.Process.Async.Preciseness.TopDown
import Mpst.Process.Sync.Tests
import Mpst.Scoped.Async.Association.Liveness.Projection
import Mpst.Scoped.Async.Association.Receive.Projection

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

private theorem two_sends_wellFormed :
    RuntimeWellFormedWith (PayloadSubsort Eq) (Scoped.Async.initial twoSends) :=
  ⟨by decide, by decide, balancedPlusWith_initial_iff.mpr (FiniteRuntime.ready
    (.ready .end .nil) .nil).balancedWith⟩

/-- The fair-liveness theorem applies to computed projections, including
the sender that can enqueue both messages before either receive. -/
example : ∃ endpoints : Scoped.Async.Endpoints 3 String Unit,
    (∀ role, Global.projectFull role twoSends = some (endpoints role)) ∧
    ContextLive (subsort := Eq) (observe := Local.observes) (fun role => some ([], endpoints role)) := by
  have succeeds : ∀ role, (Global.projectFull role twoSends).isSome := by native_decide
  have computed (role : Fin 3) := Option.isSome_iff_exists.mp (succeeds role)
  exact ⟨fun role => (computed role).choose, fun role => (computed role).choose_spec,
    initial_projections_live (fun _ => rfl) (fun first second => first.trans second) two_sends_wellFormed
      (fun role => (computed role).choose_spec)⟩

private def twoSendEndpoints (role : Fin 3) : Endpoint :=
  if role = 0 then
    .mu (.branch (.send, 1) "Control" [] (.mu (.branch (.send, 2) "Data" [] .end .nil)) .nil)
  else if role = 1 then
    .mu (.branch (.receive, 0) "Control" [] .end .nil)
  else
    .mu (.branch (.receive, 0) "Data" [] .end .nil)

private theorem two_send_roles (role : Fin 3) : role = 0 ∨ role = 1 ∨ role = 2 := by omega

/-- Characteristic processes of the two-send protocol's executable projections are live. -/
example : Mpst.Process.Async.ProcessLive
    (Mpst.Process.Configuration.initial
      (fun role => Mpst.Process.characteristic (fun (_ : Unit) => ()) (twoSendEndpoints role))) := by
  have projected : ∀ role, Global.projectFull role twoSends = some (twoSendEndpoints role) := by
    intro role
    rcases two_send_roles role with rfl | rfl | rfl <;> native_decide
  have valid : ∀ role, (twoSendEndpoints role).guarded ∧ (twoSendEndpoints role).distinctLabels ∧
      Global.peersDistinct role (twoSendEndpoints role) := by
    intro role
    rcases two_send_roles role with rfl | rfl | rfl
    all_goals
      refine ⟨by decide, by decide, ?_⟩
      simp [twoSendEndpoints, Global.peersDistinct, Term.AllGuards, Branches.AllGuards]
  have subtypes (role : Fin 3) : Local.Async.AsyncSubtype (twoSendEndpoints role) (twoSendEndpoints role) := by
    obtain ⟨invariant, initial, progress⟩ := Local.validated_observations (valid role).1 (valid role).2.1
    have observes (source : Endpoint) (holds : invariant source) :
        ∃ head, Local.observes source head ∧ ∀ alt ∈ head.alternatives, invariant alt.next := by
      obtain ⟨head, seen, _, children⟩ := progress source holds
      exact ⟨head, seen, children⟩
    exact (Local.SyncSub.refl observes initial).async
      Local.observes_functional Local.observes_functional
  exact Mpst.Process.Async.initial_process_live_of_projections two_sends_wellFormed projected subtypes valid valid
    (fun role => Mpst.Process.characteristic_typed _ (twoSendEndpoints role))

end Mpst.Examples.AsyncAssociation
