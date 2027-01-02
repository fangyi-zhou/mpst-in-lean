import Mpst.Scoped.Async.Semantics

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => State (Fin n) Label SortName 0

/-- A role appears along a finite path in the runtime protocol. Unselected
alternatives offer possible paths until a send chooses one of them. -/
inductive Participates (role : Fin n) : G → Prop where
  | ready :
      role = channel.sender ∨ role = channel.receiver →
      Participates role (.branch (.ready channel) label sorts first rest)
  | pending :
      role = channel.receiver →
      Participates role (.branch (.pending channel selected) label sorts first rest)
  | underReady :
      At picked payloads next index (.cons label sorts first rest) →
      Participates role next → Participates role (.branch (.ready channel) label sorts first rest)
  | underPending :
      At picked payloads next selected (.cons label sorts first rest) →
      Participates role next → Participates role (.branch (.pending channel selected) label sorts first rest)
  | unfold : Participates role body.unfold → Participates role (.mu body)

/-- The acting role occurs in the source of a global step, and any role that
occurs in the residual also occurred in that source. -/
theorem Step.participation {event : Event (Fin n) Label SortName} {before after : G}
    (step : Step event before after) (role : Fin n) :
    Participates event.subject before ∧ (Participates role after → Participates role before) := by
  refine Step.rec
    (motive_1 := fun event before after _ =>
      Participates event.subject before ∧ (Participates role after → Participates role before))
    (motive_2 := fun _ before after _ => ∀ {label sorts next index},
      At label sorts next index after → ∃ previous, At label sorts previous index before ∧
        (Participates role next → Participates role previous))
    (motive_3 := fun event index before after _ =>
      (∃ (label : Label) (sorts : List SortName) (previous : G),
        At label sorts previous index before ∧ Participates event.subject previous) ∧
      (∀ {label sorts next}, At label sorts next index after → ∃ previous,
        At label sorts previous index before ∧ (Participates role next → Participates role previous)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ a
    refine ⟨.ready (.inl rfl), ?_⟩
    intro occurs
    cases occurs with
    | pending receiver => exact .ready (.inr receiver)
    | underPending selected deeper => exact .underReady selected deeper
  · intro _ _ _ _ _ _ a _
    refine ⟨.ready (.inl rfl), ?_⟩
    intro occurs
    cases occurs with
    | pending receiver => exact .ready (.inr receiver)
    | underPending selected deeper => exact .underReady selected deeper
  · intro _ _ a
    exact ⟨.pending rfl, .underPending .here⟩
  · intro _ _ _ _ _ _ a selected
    exact ⟨.pending rfl, .underPending (.there selected)⟩
  · intro _ _ _ _ ih
    refine ⟨.unfold ih.1, ?_⟩
    intro occurs
    exact .unfold (ih.2 occurs)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ih ihRest
    refine ⟨.underReady .here ih.1, ?_⟩
    intro occurs
    cases occurs with
    | ready visible => exact .ready visible
    | underReady selected deeper =>
      cases selected with
      | here => exact .underReady .here (ih.2 deeper)
      | there pos =>
        obtain ⟨_, previous, preserve⟩ := ihRest pos
        exact .underReady (.there previous) (preserve deeper)
  · intro _ _ _ _ _ _ _ _ _ ih
    refine ⟨.underPending .here ih.1, ?_⟩
    intro occurs
    cases occurs with
    | pending receiver => exact .pending receiver
    | underPending selected deeper =>
      cases selected
      exact .underPending .here (ih.2 deeper)
  · intro _ _ _ _ _ _ _ _ _ _ ih
    obtain ⟨_, _, _, previous, actor⟩ := ih.1
    refine ⟨.underPending (.there previous) actor, ?_⟩
    intro occurs
    cases occurs with
    | pending receiver => exact .pending receiver
    | underPending selected deeper =>
      cases selected with
      | there tail =>
        obtain ⟨_, before, preserve⟩ := ih.2 tail
        exact .underPending (.there before) (preserve deeper)
  · intro _ _ _ _ _ selected
    cases selected
  · intro _ _ _ _ _ _ _ _ _ ih ihRest _ _ _ _ selected
    cases selected with
    | here => exact ⟨_, .here, ih.2⟩
    | there pos =>
      obtain ⟨_, previous, preserve⟩ := ihRest pos
      exact ⟨_, .there previous, preserve⟩
  · intro _ _ _ _ _ _ _ ih
    refine ⟨⟨_, _, _, .here, ih.1⟩, ?_⟩
    intro _ _ _ selected
    cases selected
    exact ⟨_, .here, ih.2⟩
  · intro _ _ _ _ _ _ _ _ ih
    obtain ⟨label, sorts, previous, pos, actor⟩ := ih.1
    refine ⟨⟨label, sorts, previous, .there pos, actor⟩, ?_⟩
    intro _ _ _ selected
    cases selected with
    | there pos =>
      obtain ⟨_, previous, preserve⟩ := ih.2 pos
      exact ⟨_, .there previous, preserve⟩

end Mpst.Scoped.Async
