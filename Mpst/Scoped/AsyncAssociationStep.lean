import Mpst.Scoped.Async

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
  /-- The global transitions of Pischke, Masters, and Yoshida, Definition 7.
  A send retains its selected continuation as a singleton pending branch.
  An anticipated send by the original sender may retain any nonempty
  selection of the branches that can perform it. -/
  inductive Step : Action → Runtime → Runtime → Prop where
    | send {message : Communication Role Label SortName} :
        At message.label message.payloads next index (.cons label sorts first rest) →
        Step ⟨.send, message⟩
          (.branch (.ready (Global.channel message)) label sorts first rest)
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
    | receive {message : Communication Role Label SortName} :
        Step ⟨.receive, message⟩
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) next
    | unfold : Step event body.unfold after → Step event (.mu body) after
    | underReady {event : Action} {channel : Channel Role} :
        event.subject ≠ channel.sender →
        StepMenu event false (.cons label sorts first rest) (.cons label sorts nextFirst nextRest) →
        Step event (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) label sorts nextFirst nextRest)
    | anticipateSend {message : Communication Role Label SortName} {channel : Channel Role} :
        message.sender = channel.sender → message.receiver ≠ channel.receiver →
        StepMenu ⟨.send, message⟩ true (.cons label sorts first rest) (.cons kept payload nextFirst nextRest) →
        Step ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) kept payload nextFirst nextRest)
    | underPending {event : Action} {channel : Channel Role} :
        PermitsUnderPending event channel → Step event first nextFirst →
        Step event (.branch (.pending channel 0) label sorts first .nil)
          (.branch (.pending channel 0) label sorts nextFirst .nil)

  /-- Advance the retained alternatives and preserve their labels, payloads
  and order. The flag permits dropping alternatives only for send anticipation. -/
  inductive StepMenu : Action → Bool → Menu → Menu → Prop where
    | nil : StepMenu event canDiscard .nil .nil
    | keep : Step event before after → StepMenu event canDiscard rest nextRest →
        StepMenu event canDiscard (.cons label sorts before rest) (.cons label sorts after nextRest)
    | discard : StepMenu event true rest nextRest →
        StepMenu event true (.cons label sorts before rest) nextRest
end

/-- Receiving on the head pending channel consumes its recorded message
and exposes its continuation. -/
theorem pending_receive_eq {event : Action} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next after : Runtime}
    (receiving : event.direction = .receive) (same : Global.channel event.communication = channel)
    (moved : Step event (.branch (.pending channel 0) label sorts next .nil) after) :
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
