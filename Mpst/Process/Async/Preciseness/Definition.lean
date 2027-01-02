import Mpst.Process.Sync.Safety
import Mpst.Process.Async.Schedule
import Mpst.Scoped.Characteristic.Global

namespace Mpst.Process.Async

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Network" => Configuration n Label Value
local notation "Program" => Proc (Fin n) Label Value 0

def WaitsFor (program : Program) (peer : Fin n) : Prop :=
  ∃ inputs, Exposes program (.recv peer inputs)

def TypeWaitsFor (types : Types) (channel : Cfsm.Channel n) : Prop :=
  Scoped.Local.Ready (types.endpoints channel.receiver) .receive channel.sender

/-- Liveness of an asynchronous typing environment, including its queues. -/
def TypeLive (types : Types) : Prop :=
  Cfsm.Live Scoped.Async.Configuration.step Scoped.Async.Configuration.queues TypeWaitsFor types

theorem TypeLive.after_run {before after : Types} {events : List (Scoped.Async.FifoEvent n Label SortName)}
    (live : TypeLive before) (run : Run Scoped.Async.Configuration.step events before after) : TypeLive after :=
  Cfsm.Live.after_run Scoped.Async.Configuration.persistent live run

/-- A local action can be reached by following a program in isolation,
supplying any payload accepted by its inputs. -/
def MayAct (program : Program) (direction : Direction) (peer : Fin n) : Prop :=
  ∃ (trace : List (Direction × Fin n × Message Label Value)) (current : Program)
      (message : Message Label Value) (next : Program),
    Run (fun event before after => Step event.2.1 event.2.2 event.1 before after) trace program current ∧
      Step peer message direction current next

/-- The communication errors of the asynchronous process calculus. The
language has total values and evaluated tests, so it has no evaluation
errors. Deadlock requires an empty FIFO on every channel currently awaited. -/
inductive Error (network : Network) : Prop where
  | mismatch (channel : Cfsm.Channel n) (message : Message Label Value) (rest : List (Message Label Value)) :
      network.queues channel = message :: rest →
      WaitsFor (network.programs channel.receiver) channel.sender →
      (∀ next, ¬ Step channel.sender message .receive (network.programs channel.receiver) next) →
      Error network
  | orphan (channel : Cfsm.Channel n) :
      network.queues channel ≠ [] →
      ¬ MayAct (network.programs channel.receiver) .receive channel.sender →
      Error network
  | starvation (channel : Cfsm.Channel n) :
      WaitsFor (network.programs channel.receiver) channel.sender →
      network.queues channel = [] →
      ¬ MayAct (network.programs channel.sender) .send channel.receiver →
      Error network
  | deadlock :
      (∀ role, Terminates (network.programs role) ∨ ∃ peer, WaitsFor (network.programs role) peer) →
      (∃ role peer, WaitsFor (network.programs role) peer) →
      (∀ channel : Cfsm.Channel n,
        WaitsFor (network.programs channel.receiver) channel.sender → network.queues channel = []) →
      Error network

def CanReachError (network : Network) : Prop :=
  ∃ trace after, Run Configuration.step trace network after ∧ Error after

/-- Local endpoints are guarded, label-deterministic and do not address their
own participant. These conditions are independent of network liveness. -/
def ValidEndpoints [DecidableEq Label] (endpoints : Scoped.Async.Endpoints n Label SortName) : Prop :=
  ∀ role, (endpoints role).guarded ∧ (endpoints role).distinctLabels ∧
    Scoped.Global.peersDistinct role (endpoints role)

/-- The peers are typed with the given endpoint at the hole in a live
environment. Peers may start with queued messages. The hole starts with
an empty outgoing queue, as in the replacement experiment. -/
def Accepts [DecidableEq Label] (context : Sync.Context n Label Value) (queues : Cfsm.Queues n (Message Label Value))
    (expected : Scoped.Async.Endpoint n Label SortName) : Prop :=
  (∀ channel, channel.sender = context.hole → queues channel = []) ∧
    ∃ endpoints : Scoped.Async.Endpoints n Label SortName,
      endpoints context.hole = expected ∧ ValidEndpoints endpoints ∧
      TypeLive ⟨endpoints, fun channel => (queues channel).map Message.erase⟩ ∧
      ∀ role (other : role ≠ context.hole), Typed (context.peers role other) (endpoints role)

/-- Operational asynchronous replacement uses the same peers and queues for
every well-typed implementation of the candidate. -/
def SafeReplacementAt [DecidableEq Label] (context : Sync.Context n Label Value)
    (queues : Cfsm.Queues n (Message Label Value)) (candidate expected : Scoped.Async.Endpoint n Label SortName) :
    Prop :=
  Accepts context queues expected →
    ∀ program, Typed program candidate → ¬ CanReachError ⟨context.plug program, queues⟩

end Mpst.Process.Async
