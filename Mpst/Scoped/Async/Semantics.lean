import Mpst.Scoped.Syntax.Reduction
import Mpst.Scoped.Syntax.Local

namespace Mpst.Scoped.Async

variable {Role Label SortName : Type} {depth : Nat}

/-- One endpoint's observable action. Both directions name the same directed channel. -/
structure Event (Role Label SortName : Type) where
  direction : Direction
  communication : Communication Role Label SortName

def Event.subject (event : Event Role Label SortName) : Role :=
  match event.direction with
  | .send => event.communication.sender
  | .receive => event.communication.receiver

/-- A pending interaction records the selected branch's zero-based position
in the original offer. Only that branch can advance before the receive. -/
inductive Phase (Role : Type) where
  | ready (channel : Channel Role)
  | pending (channel : Channel Role) (selected : Nat)

abbrev State (Role Label SortName : Type) := Term (Phase Role) Label SortName

abbrev Alternatives (Role Label SortName : Type) := Branches (Phase Role) Label SortName

mutual
  def initial : {depth : Nat} → Scoped.Global Role Label SortName depth → State Role Label SortName depth
    | _, .end => .end
    | _, .var index => .var index
    | _, .mu body => .mu (initial body)
    | _, .branch channel label sorts next rest =>
      .branch (.ready channel) label sorts (initial next) (initialAlternatives rest)

  def initialAlternatives : {depth : Nat} → Branches (Channel Role) Label SortName depth →
      Alternatives Role Label SortName depth
    | _, .nil => .nil
    | _, .cons label sorts next rest => .cons label sorts (initial next) (initialAlternatives rest)
end

/-- The label, sorts, and continuation at a position in the tail of an offer. -/
inductive At (label : Label) (sorts : List SortName) (next : State Role Label SortName depth) :
    Nat → Alternatives Role Label SortName depth → Prop where
  | here : At label sorts next 0 (.cons label sorts next rest)
  | there : At label sorts next index rest →
      At label sorts next (index + 1) (.cons other payload continuation rest)

local notation "G" => State Role Label SortName depth
local notation "Alts" => Alternatives Role Label SortName depth

mutual
  /-- Asynchronous global transitions, including sends awaiting a receive.
  Before selection, only a role outside the channel may advance, and the
  event must be available in every continuation. After selection, the sender
  may run ahead in the selected continuation while the receiver still waits. -/
  inductive Step : Event Role Label SortName → G → G → Prop where
    | sendHead {a : Communication Role Label SortName} :
        Step ⟨.send, a⟩
          (.branch (.ready (Global.channel a)) a.label a.payloads next rest)
          (.branch (.pending (Global.channel a) 0) a.label a.payloads next rest)
    | sendTail {a : Communication Role Label SortName} :
        At a.label a.payloads next index rest →
        Step ⟨.send, a⟩
          (.branch (.ready (Global.channel a)) label sorts first rest)
          (.branch (.pending (Global.channel a) (index + 1)) label sorts first rest)
    | receiveHead {a : Communication Role Label SortName} :
        Step ⟨.receive, a⟩ (.branch (.pending (Global.channel a) 0) a.label a.payloads next rest) next
    | receiveTail {a : Communication Role Label SortName} :
        At a.label a.payloads next index rest →
        Step ⟨.receive, a⟩
          (.branch (.pending (Global.channel a) (index + 1)) label sorts first rest) next
    | unfold : Step event (Term.unfold body) after → Step event (.mu body) after
    | underReady {event : Event Role Label SortName} {channel : Channel Role} :
        event.subject ≠ channel.sender →
        event.subject ≠ channel.receiver →
        Step event first nextFirst → StepAll event rest nextRest →
        Step event (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) label sorts nextFirst nextRest)
    | underPendingHead {event : Event Role Label SortName} {channel : Channel Role} :
        event.subject ≠ channel.receiver →
        Step event first nextFirst →
        Step event (.branch (.pending channel 0) label sorts first rest)
          (.branch (.pending channel 0) label sorts nextFirst rest)
    | underPendingTail {event : Event Role Label SortName} {channel : Channel Role} :
        event.subject ≠ channel.receiver →
        StepAt event index rest nextRest →
        Step event (.branch (.pending channel (index + 1)) label sorts first rest)
          (.branch (.pending channel (index + 1)) label sorts first nextRest)

  inductive StepAll : Event Role Label SortName → Alts → Alts → Prop where
    | nil : StepAll event .nil .nil
    | cons : Step event before after → StepAll event rest nextRest →
        StepAll event (.cons label sorts before rest) (.cons label sorts after nextRest)

  inductive StepAt : Event Role Label SortName → Nat → Alts → Alts → Prop where
    | here : Step event before after →
        StepAt event 0 (.cons label sorts before rest) (.cons label sorts after rest)
    | there : StepAt event index rest nextRest →
        StepAt event (index + 1) (.cons label sorts next rest) (.cons label sorts next nextRest)
end

/-- Once the head branch has been sent, the receiver can act only by
receiving that message. This is the local ordering barrier for FIFO. -/
theorem receive_pending_head {event : Event Role Label SortName} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next after : G} {rest : Alts}
    (receiver : event.subject = channel.receiver)
    (step : Step event (.branch (.pending channel 0) label sorts next rest) after) :
    event.direction = .receive ∧ event.communication.label = label ∧ after = next := by
  cases step with
  | receiveHead => exact ⟨rfl, rfl, rfl⟩
  | underPendingHead different _ => exact (different receiver).elim

/-- A finite sequence of separate send and receive events from an initial type. -/
def Traces (global : Scoped.Global Role Label SortName 0)
    (trace : List (Event Role Label SortName)) : Prop :=
  ∃ after, Run Step trace (initial global) after

end Mpst.Scoped.Async
