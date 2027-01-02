import Mpst.Scribble.Pipeline.Async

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

namespace ScribbleChoices.AsyncPipeline

open Mpst Mpst.Scribble Surface.Async

private def declaration (text name : String) : Option Protocol := do
  let doc ← (Scribble.parse text).toOption
  doc.protocols.find? (·.name.text == name)

private def test2 := (declaration (include_str "ChoiceRec.scr") "Test2").get (by native_decide)
private def test3 := (declaration (include_str "ChoiceRec.scr") "Test3").get (by native_decide)
private def simple := (declaration
  "protocol Direct(role C, role S) { choice at C { m() from C to S; } or { fin() from C to S; } }"
  "Direct").get (by native_decide)

private def reordered := (declaration
  "protocol P(role S, role Idle, role C) { rec X { m() from C to S; choice at C { continue X; } or { fin() from C to S; } } }"
  "P").get (by native_decide)

private def msg : Action := ⟨"C", "S", by decide, "m", []⟩
private def fin : Action := ⟨"C", "S", by decide, "fin", []⟩
private def loop : Surface.Source 0 :=
  .mu (Surface.send msg (Surface.choice "C" (.var 0) (Surface.send fin .end)))

deriving instance DecidableEq for Communication
deriving instance DecidableEq for Surface.Node

private def resolves (p : Protocol) :=
  (resolveProtocol p).toOption.map Resolved.source = some loop

private theorem source {p : Protocol} (eq : resolves p) {trace} (path : Traces loop trace) :
    p.AsyncTraces trace := by
  unfold resolves at eq
  cases found : resolveProtocol p with
  | error => simp [found, Except.toOption] at eq
  | ok r =>
    simp [found, Except.toOption] at eq
    exact ⟨r, found, eq.symm ▸ path⟩

private def outstanding : List (Event String) := [⟨.send, msg⟩, ⟨.send, msg⟩]
private def complete : List (Event String) := outstanding ++
  [⟨.receive, msg⟩, ⟨.receive, msg⟩, ⟨.send, fin⟩, ⟨.receive, fin⟩]

private theorem twoSends : Traces loop outstanding :=
  ⟨_, .cons (.unfold .send) (.cons (.wait (by decide) (.left rfl (.unfold .send))) .empty)⟩

private theorem exchange : Traces loop complete :=
  ⟨_, .cons (.unfold .send) (.cons (.wait (by decide) (.left rfl (.unfold .send)))
    (.cons .receive (.cons .receive (.cons (.right rfl .send) (.cons .receive .empty)))))⟩

private def admits (c : CompiledProtocol) (trace : List (Event String)) : Prop :=
  ∃ events : List (Event c.table.Role), events.map c.table.event = trace ∧
    ∃ after, Run Cfsm.Step (events.map Scoped.Async.Event.toCfsm) (Cfsm.initial c.network) after

private theorem checkRuns (p : Protocol) (eq : resolves p) (mode : ProjectionMode)
    (ok : (p.compile mode).toOption.isSome) :
    let out := (p.compile mode).toOption.get ok
    admits out.val [] ∧ admits out.val outstanding ∧ admits out.val complete := by
  let out := (p.compile mode).toOption.get ok
  have lift (trace) (run : Traces loop trace) : admits out.val trace :=
    (out.val.named_source_traces_iff out.property.1 trace).mp (source eq run)
  exact ⟨lift [] ⟨_, .empty⟩, lift _ twoSends, lift _ exchange⟩

example (mode : ProjectionMode) :
    let c := (test2.compile mode).toOption.get (by cases mode <;> native_decide)
    admits c.val [] ∧ admits c.val outstanding ∧ admits c.val complete :=
  checkRuns test2 (by unfold resolves; native_decide) mode _

example (mode : ProjectionMode) :
    let c := (reordered.compile mode).toOption.get (by cases mode <;> native_decide)
    admits c.val [] ∧ admits c.val outstanding ∧ admits c.val complete :=
  checkRuns reordered (by unfold resolves; native_decide) mode _

example (mode : ProjectionMode) :
    let out := (test3.compile mode).toOption.get (by cases mode <;> native_decide)
    ∀ trace, test3.AsyncTraces trace ↔ admits out.val trace := by
  intro out trace
  exact out.val.named_source_traces_iff out.property.1 trace

/-- Exercise named lowering without projection on the direct and graph paths. -/
private theorem namedLowering (p : Protocol) (ok : (lowerProtocol p).toOption.isSome)
    (events : List (Event String)) :
    p.AsyncTraces events ↔ Scoped.Async.Traces ((lowerProtocol p).toOption.get ok).type events := by
  revert ok
  cases h : lowerProtocol p with
  | error => simp [Except.toOption]
  | ok g => intro _; exact lowerProtocol_surface_async_trace_iff h events

example (events : List (Event String)) :
    simple.AsyncTraces events ↔
      Scoped.Async.Traces ((lowerProtocol simple).toOption.get (by native_decide)).type events :=
  namedLowering simple _ events

example (events : List (Event String)) :
    test2.AsyncTraces events ↔
      Scoped.Async.Traces ((lowerProtocol test2).toOption.get (by native_decide)).type events :=
  namedLowering test2 _ events

end ScribbleChoices.AsyncPipeline
