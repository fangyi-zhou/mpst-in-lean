import Mpst.Process.Network
import Mpst.Process.Head
import Mpst.Theory.FifoProduct

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type} {depth : Nat}

/-- A local head chooses one peer and direction for its entire menu. -/
theorem Step.direction_peer {before firstAfter secondAfter : Local Role Label SortName depth}
    {firstDir secondDir : Direction} {firstPeer secondPeer : Role}
    {firstLabel secondLabel : Label} {firstSorts secondSorts : List SortName}
    (first : Step firstDir firstPeer firstLabel firstSorts before firstAfter)
    (second : Step secondDir secondPeer secondLabel secondSorts before secondAfter) :
    firstDir = secondDir ∧ firstPeer = secondPeer := by
  obtain ⟨_, firstExposes, firstHead⟩ := first.exposes
  obtain ⟨_, secondExposes, secondHead⟩ := second.exposes
  obtain rfl := firstExposes.unique secondExposes
  cases firstHead
  cases secondHead
  exact ⟨rfl, rfl⟩

end Mpst.Scoped.Local

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

theorem Configuration.receiveUnique :
    Cfsm.ReceiveUnique (Configuration.step (n := n) (Label := Label) (SortName := SortName)) :=
  Cfsm.receiveUnique_of_queueSteps Configuration.queues (fun move => move.2.2)

theorem Configuration.persistent :
    Cfsm.Persistent (Configuration.step (n := n) (Label := Label) (SortName := SortName)) := by
  apply Cfsm.persistent_of_product Configuration.endpoints Configuration.queues EndpointStep
    (fun endpoints queues => ⟨⟨endpoints, queues⟩, rfl, rfl⟩) (fun {_ _ _} => Iff.rfl)
  intro first second _ _ _ subject left right
  obtain ⟨direction, peer⟩ := Local.Step.direction_peer left right
  exact Cfsm.Event.key_of_subject_peer direction subject peer

theorem Configuration.exists_fair (state : Configuration n Label SortName) :
    ∃ execution : Cfsm.Execution Configuration.step,
      execution.states 0 = state ∧ execution.Fair :=
  Cfsm.exists_fair Configuration.persistent Configuration.receiveUnique state

end Mpst.Scoped.Async

namespace Mpst.Process

variable {n : Nat} {Role Label SortName : Type} {Value : SortName → Type} {depth : Nat}

/-- An exposed process has a fixed peer and direction for its next action. -/
theorem Step.direction_peer {program left right : Proc Role Label Value depth}
    {firstPeer secondPeer : Role} {firstMessage secondMessage : Message Label Value}
    {firstDir secondDir : Direction}
    (first : Step firstPeer firstMessage firstDir program left)
    (second : Step secondPeer secondMessage secondDir program right) :
    firstDir = secondDir ∧ firstPeer = secondPeer := by
  induction first generalizing secondPeer secondMessage secondDir right with
  | send => cases second; exact ⟨rfl, rfl⟩
  | recv => cases second; exact ⟨rfl, rfl⟩
  | condTrue _ ih => cases second with | condTrue move => exact ih move
  | condFalse _ ih => cases second with | condFalse move => exact ih move
  | roll _ ih => cases second with | roll move => exact ih move
  | unfold _ ih => cases second with | unfold move => exact ih move

theorem Configuration.receiveUnique :
    Cfsm.ReceiveUnique (Configuration.step (n := n) (Label := Label) (Value := Value)) :=
  Cfsm.receiveUnique_of_queueSteps Configuration.queues (fun move => move.2.2)

theorem Configuration.persistent :
    Cfsm.Persistent (Configuration.step (n := n) (Label := Label) (Value := Value)) := by
  apply Cfsm.persistent_of_product Configuration.programs Configuration.queues
    (fun event before after => Step (Scoped.Async.peer (Event.erase event)) event.message event.direction before after)
    (fun programs queues => ⟨⟨programs, queues⟩, rfl, rfl⟩) (fun {_ _ _} => Iff.rfl)
  intro first second _ _ _ subject left right
  obtain ⟨direction, peer⟩ := left.direction_peer right
  exact Cfsm.Event.key_of_subject_peer direction subject peer

theorem Configuration.exists_fair (state : Configuration n Label Value) :
    ∃ execution : Cfsm.Execution Configuration.step,
      execution.states 0 = state ∧ execution.Fair :=
  Cfsm.exists_fair Configuration.persistent Configuration.receiveUnique state

end Mpst.Process
