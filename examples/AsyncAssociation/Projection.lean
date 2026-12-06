import Mpst.Scoped.AsyncAssociationProjection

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
example : Projects Local.observes 0
    (.branch (.pending control 0) "Control" []
      (.branch (.pending data 0) "Data" [] .end .nil) .nil)
    [(2, ("Data", [])), (1, ("Control", []))] (.end : Endpoint) := by
  refine Projects.of_head (fun _ => end_visible) (by decide) .branch
    (.pendingSender rfl (.swap (by decide)) ?_)
  exact Projects.of_head (fun _ => end_visible) (by decide) .branch
    (.pendingSender rfl .refl (.terminated end_visible))

end Mpst.Examples.AsyncAssociation
