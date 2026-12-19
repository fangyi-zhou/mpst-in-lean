import Mpst.Scribble.SurfaceAsync

namespace Mpst.Scribble.Surface.Async.Examples

private def x : Action := ⟨"A", "B", by decide, "x", []⟩
private def y : Action := ⟨"A", "B", by decide, "y", []⟩
private def z : Action := ⟨"A", "B", by decide, "z", []⟩
private def ping : Action := ⟨"C", "D", by decide, "ping", []⟩
private def toB : Action := ⟨"C", "B", by decide, "note", []⟩
private def reply : Action := ⟨"B", "A", by decide, "reply", []⟩

local notation "S" => State String 0

example : Traces (send x (send y .end)) [⟨.send, x⟩] :=
  ⟨_, .cons .send .empty⟩

example : Run Step [⟨.send, x⟩, ⟨.send, y⟩, ⟨.receive, x⟩, ⟨.receive, y⟩]
    (ready x (ready y .end) : S) .end :=
  .cons .send (.cons (.wait (by decide) .send) (.cons .receive (.cons .receive .empty)))

example {t : S} : ¬ Step ⟨.receive, y⟩ (pending x (pending y .end)) t := by
  intro h
  generalize eq : y = a at h
  cases h with
  | receive => exact absurd (congrArg Communication.label eq) (by decide)
  | wait other _ => subst a; exact other rfl

example {t : S} : ¬ Step ⟨.receive, x⟩ .end t := by intro h; cases h

example {t : S} : ¬ Step ⟨.send, reply⟩ (pending x (ready reply .end)) t := by
  intro h
  cases h with
  | wait other _ => exact other rfl

example : Step ⟨.send, toB⟩ (ready x (ready toB .end) : S) (ready x (pending toB .end)) :=
  .pass (by decide) (by decide) .send

private def common (a : Action) : S := ready a (ready ping .end)
private def ahead (a : Action) : S := ready a (pending ping .end)

private theorem early : Step ⟨.send, ping⟩ (choice "A" (common x) (common y)) (choice "A" (ahead x) (ahead y)) :=
  .both (by decide) (.pass (by decide) (by decide) .send) (.pass (by decide) (by decide) .send)

example : Run Step [⟨.send, ping⟩, ⟨.receive, ping⟩, ⟨.send, y⟩]
    (choice "A" (common x) (common y)) (pending y .end) :=
  .cons early (.cons (.both (by decide) (.pass (by decide) (by decide) .receive)
    (.pass (by decide) (by decide) .receive)) (.cons (.right rfl .send) .empty))

example : Run Step [⟨.send, ping⟩, ⟨.send, x⟩, ⟨.receive, ping⟩]
    (choice "A" (common x) (common y)) (pending x .end) :=
  .cons early (.cons (.left rfl .send) (.cons (.wait (by decide) .receive) .empty))

example {t : S} : ¬ Step ⟨.send, ping⟩ (choice "A" (common x) (ready y .end)) t := by
  intro h
  generalize eq : ping = a at h
  have diff : a.sender ≠ "A" := by subst a; decide
  cases h with
  | left same _ | right same _ => exact diff same
  | both _ _ h =>
    cases h with
    | send => exact diff rfl
    | pass _ _ inner => cases inner

example : Run Step [⟨.send, z⟩, ⟨.send, x⟩]
    (choice "A" (common x) (choice "A" (common y) (ready z (ready x .end))) : S)
    (pending z (pending x .end)) :=
  .cons (.right rfl (.right rfl .send)) (.cons (.wait (by decide) .send) .empty)

example {t : S} : ¬ Step ⟨.send, ping⟩ (pending z (pending x .end)) t := by
  intro h
  cases h with | wait _ h => cases h with | wait _ h => cases h

private def loop : S := .mu (ready x (ready ping (.var 0)))

example : Run Step [⟨.send, x⟩, ⟨.receive, x⟩, ⟨.send, x⟩, ⟨.receive, x⟩]
    loop (ready ping (ready ping loop)) :=
  .cons (.unfold .send) (.cons .receive (.cons (.pass (by decide) (by decide) (.unfold .send))
    (.cons (.pass (by decide) (by decide) .receive) .empty)))

private def nested : S := .mu (choice "A" (ready x (.mu (ready y (.var 1)))) (ready z .end))

example : Run Step [⟨.send, x⟩, ⟨.receive, x⟩, ⟨.send, y⟩, ⟨.receive, y⟩, ⟨.send, z⟩]
    nested (pending z .end) :=
  .cons (.unfold (.left rfl .send)) (.cons .receive (.cons (.unfold .send)
    (.cons .receive (.cons (.unfold (.right rfl .send)) .empty))))

end Mpst.Scribble.Surface.Async.Examples
