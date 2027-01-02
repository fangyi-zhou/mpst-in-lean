import Mpst.Process.Core.Head
import Mpst.Process.Core.Network

namespace Mpst.Process.Sync

variable {Label SortName : Type} {Value : SortName → Type} {n : Nat}

/-- A rendezvous advances exactly two participants on a single channel. -/
structure Rendezvous {State Payload : Type}
    (step : Direction → Fin n → Payload → State → State → Prop)
    (channel : Cfsm.Channel n) (message : Payload) (before after : Fin n → State) : Prop where
  send : step .send channel.receiver message (before channel.sender) (after channel.sender)
  receive : step .receive channel.sender message (before channel.receiver) (after channel.receiver)
  idle : ∀ role, role ≠ channel.sender → role ≠ channel.receiver → after role = before role

abbrev Action (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) :=
  Cfsm.Channel n × Message Label Value

abbrev TypeAction (n : Nat) (Label SortName : Type) := Cfsm.Channel n × (Label × List SortName)

def Action.erase (action : Action n Label Value) : TypeAction n Label SortName :=
  (action.1, action.2.erase)

def step (action : Action n Label Value) (before after : Programs n Label Value) : Prop :=
  Rendezvous (fun direction peer message => Process.Step peer message direction) action.1 action.2 before after

def typeStep (action : TypeAction n Label SortName)
    (before after : Scoped.Async.Endpoints n Label SortName) : Prop :=
  Rendezvous (fun direction peer message =>
    Scoped.Local.Step direction peer message.1 message.2) action.1 action.2 before after

def AllTyped (programs : Programs n Label Value) (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  ∀ role, Typed (programs role) (types role)

theorem step_preservation {action : Action n Label Value} {before after : Programs n Label Value}
    {types : Scoped.Async.Endpoints n Label SortName} (move : step action before after)
    (typed : AllTyped before types) :
    ∃ residual, typeStep action.erase types residual ∧ AllTyped after residual := by
  obtain ⟨senderType, send, senderTyped⟩ := move.send.preservation (typed action.1.sender)
  obtain ⟨receiverType, receive, receiverTyped⟩ := move.receive.preservation (typed action.1.receiver)
  let residual : Scoped.Async.Endpoints n Label SortName := fun role =>
    if role = action.1.sender then senderType
    else if role = action.1.receiver then receiverType
    else types role
  have sender : residual action.1.sender = senderType := by simp [residual]
  have receiver : residual action.1.receiver = receiverType := by simp [residual, action.1.distinct.symm]
  have idle (role : Fin n) (otherSender : role ≠ action.1.sender) (otherReceiver : role ≠ action.1.receiver) :
      residual role = types role := by simp [residual, otherSender, otherReceiver]
  have sendStep : Scoped.Local.Step .send action.1.receiver action.2.label action.2.sorts
      (types action.1.sender) (residual action.1.sender) := sender.symm ▸ send
  have receiveStep : Scoped.Local.Step .receive action.1.sender action.2.label action.2.sorts
      (types action.1.receiver) (residual action.1.receiver) := receiver.symm ▸ receive
  refine ⟨residual, ⟨sendStep, receiveStep, idle⟩, ?_⟩
  intro role
  by_cases isSender : role = action.1.sender
  · subst role
    exact sender.symm ▸ senderTyped
  by_cases isReceiver : role = action.1.receiver
  · subst role
    exact receiver.symm ▸ receiverTyped
  rw [move.idle role isSender isReceiver, idle role isSender isReceiver]
  exact typed role

theorem run_preservation {trace : List (Action n Label Value)} {before after : Programs n Label Value}
    {types : Scoped.Async.Endpoints n Label SortName} (run : Run step trace before after)
    (typed : AllTyped before types) :
    ∃ residual, Run typeStep (trace.map Action.erase) types residual ∧ AllTyped after residual := by
  induction run generalizing types with
  | empty => exact ⟨types, .empty, typed⟩
  | cons move _ ih =>
    obtain ⟨_, typedMove, middleTyped⟩ := step_preservation move typed
    obtain ⟨_, typedRun, finalTyped⟩ := ih middleTyped
    exact ⟨_, .cons typedMove typedRun, finalTyped⟩

def Successful (programs : Programs n Label Value) : Prop :=
  ∀ role, Terminates (programs role)

/-- An observation of failure is a finite execution to a configuration
that has a live participant and no available rendezvous. -/
def CanGetStuck (programs : Programs n Label Value) : Prop :=
  ∃ trace residual, Run step trace programs residual ∧
    ¬ Successful residual ∧ (∀ action next, ¬ step action residual next)

end Mpst.Process.Sync
