import Mpst.Scoped.AsyncAssociationSubsort
import Mpst.Scoped.Expose

namespace Mpst.Scoped.Async.Association

variable {Role Label SortName : Type} {depth : Nat}

local notation "Runtime" => State Role Label SortName depth
local notation "Menu" => Alternatives Role Label SortName depth
local notation "Action" => Event Role Label SortName

/-- The receive on an en-route channel consumes its head message. Actions on
other channels, and sends on this channel, may proceed in its continuation. -/
def PermitsUnderPending (event : Action) (channel : Channel Role) : Prop :=
  event.direction = .send ∨ Global.channel event.communication ≠ channel

mutual
  /-- Global reduction parameterized by the relation between the sent and
  declared payloads. A send records the actual payload and retains one
  continuation. An earlier send by the original sender may retain any
  nonempty subset of the branches that can take the same step. -/
  inductive StepWith (accepts : List SortName → List SortName → Prop) : Action → Runtime → Runtime → Prop where
    | send {message : Communication Role Label SortName} :
        At message.label declared next index (.cons label sorts first rest) →
        accepts message.payloads declared →
        StepWith accepts ⟨.send, message⟩
          (.branch (.ready (Global.channel message)) label sorts first rest)
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
    | receive {message : Communication Role Label SortName} :
        StepWith accepts ⟨.receive, message⟩
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) next
    | unfold : StepWith accepts event body.unfold after → StepWith accepts event (.mu body) after
    | underReady {event : Action} {channel : Channel Role} :
        event.subject ≠ channel.sender →
        StepMenuWith accepts event false (.cons label sorts first rest) (.cons label sorts nextFirst nextRest) →
        StepWith accepts event (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) label sorts nextFirst nextRest)
    | anticipateSend {message : Communication Role Label SortName} {channel : Channel Role} :
        message.sender = channel.sender → message.receiver ≠ channel.receiver →
        StepMenuWith accepts ⟨.send, message⟩ true (.cons label sorts first rest) (.cons kept payload nextFirst nextRest) →
        StepWith accepts ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) kept payload nextFirst nextRest)
    | underPending {event : Action} {channel : Channel Role} :
        PermitsUnderPending event channel → StepWith accepts event first nextFirst →
        StepWith accepts event (.branch (.pending channel 0) label sorts first .nil)
          (.branch (.pending channel 0) label sorts nextFirst .nil)

  /-- Advance the retained alternatives and preserve their labels, payloads
  and order. The flag permits dropping alternatives only for send anticipation. -/
  inductive StepMenuWith (accepts : List SortName → List SortName → Prop) : Action → Bool → Menu → Menu → Prop where
    | nil : StepMenuWith accepts event canDiscard .nil .nil
    | keep : StepWith accepts event before after → StepMenuWith accepts event canDiscard rest nextRest →
        StepMenuWith accepts event canDiscard (.cons label sorts before rest) (.cons label sorts after nextRest)
    | discard : StepMenuWith accepts event true rest nextRest →
        StepMenuWith accepts event true (.cons label sorts before rest) nextRest
end

/-- The journal's global transitions, with the declared payload in each event. -/
abbrev Step : Action → Runtime → Runtime → Prop := StepWith Eq

abbrev StepMenu : Action → Bool → Menu → Menu → Prop := StepMenuWith Eq

/-- Variance-aware reduction. Every retained branch must accept the one
actual payload carried by the send, which is recorded in its pending entry. -/
abbrev SubsortedStep (subsort : SortName → SortName → Prop) :
    Action → Runtime → Runtime → Prop := StepWith (PayloadSubsort subsort)

variable {accepts : List SortName → List SortName → Prop}

theorem StepWith.of_exposes {event : Action} {before head after : Runtime}
    (exposed : Term.Exposes before head) (moved : StepWith accepts event head after) :
    StepWith accepts event before after := by
  induction exposed with
  | «end» | branch => exact moved
  | unfold _ ih => exact .unfold (ih moved)

theorem StepWith.mono {checks : List SortName → List SortName → Prop} {event : Action} {before after : Runtime}
    (moved : StepWith accepts event before after) (included : ∀ {actual declared}, accepts actual declared → checks actual declared) :
    StepWith checks event before after := by
  refine StepWith.rec
    (motive_1 := fun event before after _ => StepWith checks event before after)
    (motive_2 := fun event discards before after _ => StepMenuWith checks event discards before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ _ selected payload
    exact .send selected (included payload)
  · intros
    exact .receive
  · intro _ _ _ _ moved
    exact .unfold moved
  · intro _ _ _ _ _ _ _ _ different _ moved
    exact .underReady different moved
  · intro _ _ _ _ _ _ _ _ _ _ same different _ moved
    exact .anticipateSend same different moved
  · intro _ _ _ _ _ _ permits _ moved
    exact .underPending permits moved
  · intros
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ first rest
    exact .keep first rest
  · intro _ _ _ _ _ _ _ tail
    exact .discard tail

theorem SubsortedStep.of_exact (subsort : SortName → SortName → Prop)
    (reflexive : ∀ sort, subsort sort sort) {event : Action} {before after : Runtime}
    (moved : Step event before after) :
    SubsortedStep subsort event before after :=
  moved.mono (fun equal => equal ▸ ListRelated.refl reflexive _)

theorem subsortedStep_eq_iff {event : Action} {before after : Runtime} :
    SubsortedStep Eq event before after ↔ Step event before after :=
  ⟨fun step => step.mono ListRelated.eq_iff.mp, SubsortedStep.of_exact Eq (fun _ => rfl)⟩

/-- Receiving on the head pending channel consumes its recorded message
and exposes its continuation. -/
theorem pending_receive_eq {event : Action} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next after : Runtime}
    (receiving : event.direction = .receive) (same : Global.channel event.communication = channel)
    (moved : StepWith accepts event (.branch (.pending channel 0) label sorts next .nil) after) :
    event.communication.label = label ∧ event.communication.payloads = sorts ∧ after = next := by
  cases moved with
  | receive => exact ⟨rfl, rfl, rfl⟩
  | underPending permitted _ =>
    rcases permitted with sends | different
    · cases receiving.symm.trans sends
    · exact (different same).elim

/-- A finite run of the global semantics from source syntax. -/
def Traces (global : Scoped.Global Role Label SortName 0) (trace : List Action) : Prop :=
  ∃ after, Run Step trace (Async.initial global) after

end Mpst.Scoped.Async.Association
