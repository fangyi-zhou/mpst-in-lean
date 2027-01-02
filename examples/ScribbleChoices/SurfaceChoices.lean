import Mpst.Scribble.Lowering.Lower

open Mpst Mpst.Scribble Mpst.Scribble.Surface

namespace ScribbleChoices

private def yes : Action := ⟨"A", "B", by decide, "yes", []⟩
private def no : Action := ⟨"A", "B", by decide, "no", []⟩
private def ping : Action := ⟨"C", "D", by decide, "ping", []⟩

private def common : Source 0 :=
  choice "A" (send yes (send ping .end)) (send no (send ping .end))

private def oneSide : Source 0 :=
  choice "A" (send yes (send ping .end)) (send no .end)

/-- Both branches can advance without resolving the decision at A. -/
example : Step ping common (choice "A" (send yes .end) (send no .end)) :=
  .both (by decide) (by decide) (.pass (by unfold Communication.Disjoint; decide) .transfer) (.pass (by unfold Communication.Disjoint; decide) .transfer)

private theorem final_transfer {a b : Action} {target : Source 0}
    (step : Step a (send b .end) target) : a = b := by
  cases step with
  | transfer => rfl
  | pass _ impossible => cases impossible

/-- With only one copy of ping, firing it would decide A's choice remotely. -/
example : ¬ ∃ residual, Step ping oneSide residual := by
  rintro ⟨_, step⟩
  cases step with
  | left same _ | right same _ => exact (by decide : ping.sender ≠ "A") same
  | both _ _ _ other =>
    exact (by decide : ping.sender ≠ no.sender) (congrArg Communication.sender (final_transfer other))

private def message : Action := ⟨"C", "S", by decide, "m", []⟩
private def finish : Action := ⟨"C", "S", by decide, "fin", []⟩

/-- Test2 in νScr's ChoiceRec. The jump is guarded by the initial m. -/
private def body : Source 1 :=
  send message (choice "C" (.var 0) (send finish .end))

private def test2 : Source 0 := .mu body
private def decision : Source 0 := choice "C" test2 (send finish .end)

theorem test2_unfold : body.unfold = send message decision := rfl

/-- After the outer unfolding of Definition 4.4, the first alternative
still has a recursion binder at its root. The immediate message pattern
of the choice clause of Definition 4.7 cannot match it. -/
theorem no_immediate_message : ¬ ∃ a next, test2 = send a next := by
  rintro ⟨_, _, same⟩
  cases same

example : Run Step [message, message, finish] test2 .end :=
  .cons (.unfold .transfer)
    (.cons (.left rfl (.unfold .transfer)) (.cons (.right rfl .transfer) .empty))

end ScribbleChoices
