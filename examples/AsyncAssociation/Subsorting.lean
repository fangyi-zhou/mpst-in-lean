import Mpst.Scoped.AsyncAssociationLocalSubtyping

namespace Mpst.Examples.AsyncAssociation

open Scoped.Local.Async

private abbrev Act := Action (Fin 2) String Nat

private def sendNarrow : Act := ⟨.send, 0, "Result", [0]⟩
private def sendWide : Act := ⟨.send, 0, "Result", [1]⟩
private def receiveNarrow : Act := ⟨.receive, 1, "Request", [0]⟩
private def receiveWide : Act := ⟨.receive, 1, "Request", [1]⟩

private theorem covariant : sendNarrow.Subsort (· ≤ ·) sendWide :=
  ⟨rfl, rfl, rfl, .cons (by decide) .nil⟩

private theorem contravariant : receiveWide.Subsort (· ≤ ·) receiveNarrow :=
  ⟨rfl, rfl, rfl, .cons (by decide) .nil⟩

/-- An early output may narrow its payload while the delayed input widens its payload. -/
example : RefinesSubsort (· ≤ ·)
    (.cons sendNarrow (.cons receiveWide .end))
    (.cons receiveNarrow (.cons sendWide .end)) := by
  have continues : RefinesSubsort (· ≤ ·) (.cons receiveWide .end) (.cons receiveNarrow .end) :=
    .cons _ contravariant (.of_step _ .end)
  refine .of_step _ (.matchAction sendNarrow sendWide [receiveNarrow] _ _ covariant ?_ ?_ continues)
  · intro skipped member
    obtain rfl := List.mem_singleton.mp member
    exact .inl rfl
  · intro _
    exact continues.sameActions _

end Mpst.Examples.AsyncAssociation
