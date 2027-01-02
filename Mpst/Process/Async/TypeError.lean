import Mpst.Process.Async.Realization
import Mpst.Scoped.Characteristic.Rounds

namespace Mpst.Process.Async

open Scoped (Local)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "Types" => Scoped.Async.Configuration n Label SortName
local notation "Network" => Configuration n Label Value
local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "Program" => Proc (Fin n) Label Value 0

/-- A direction and peer can be reached by local type transitions in isolation. -/
def TypeMayAct (type : L) (direction : Direction) (peer : Fin n) : Prop :=
  ∃ trace current, Run Scoped.Global.localStep trace type current ∧ Local.Ready current direction peer

theorem TypeMayAct.not_of_exposes_end {type : L} (done : Local.Exposes type .end)
    (direction : Direction) (peer : Fin n) : ¬ TypeMayAct type direction peer := by
  have blocked : ∀ a b label sorts next, ¬ Local.Step a b label sorts type next := by
    intro a b label sorts next move
    cases done.step_iff.mp move
  rintro ⟨trace, current, moves, ready⟩
  cases moves with
  | empty =>
    obtain ⟨label, sorts, next, action⟩ := ready
    exact blocked _ _ label sorts next action
  | cons action _ => exact blocked _ _ _ _ _ action

/-- A guard absent from the syntax stays absent throughout local execution. -/
theorem TypeMayAct.not_of_allGuards {type : L} {direction : Direction} {peer : Fin n}
    (absent : type.AllGuards (· ≠ (direction, peer))) : ¬ TypeMayAct type direction peer := by
  rintro ⟨trace, current, steps, ready⟩
  have remains : current.AllGuards (· ≠ (direction, peer)) := by
    clear ready
    induction steps with
    | empty => exact absent
    | cons step _ ih => exact ih (Local.Step.allGuards step absent).2
  obtain ⟨_, _, _, acted⟩ := ready
  exact (acted.allGuards remains).1 rfl

theorem TypeMayAct.allGuards_of_not {type : L} {direction : Direction} {peer : Fin n}
    (absent : ¬ TypeMayAct type direction peer) : type.AllGuards (· ≠ (direction, peer)) := by
  apply Local.allGuards_of_reachable_steps
  intro trace current next action ran step same
  obtain ⟨dir, other, label, sorts⟩ := action
  have ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact absent ⟨trace, current, ran, label, sorts, next, step⟩

/-- Communication errors witnessed by endpoints and FIFO signatures alone. -/
inductive TypeError (types : Types) : Prop where
  | mismatch (channel : Cfsm.Channel n) (label : Label) (sorts : List SortName)
      (rest : List (Label × List SortName)) :
      types.queues channel = (label, sorts) :: rest →
      TypeWaitsFor types channel →
      (∀ next, ¬ Local.Step .receive channel.sender label sorts (types.endpoints channel.receiver) next) →
      TypeError types
  | orphan (channel : Cfsm.Channel n) :
      types.queues channel ≠ [] →
      ¬ TypeMayAct (types.endpoints channel.receiver) .receive channel.sender →
      TypeError types
  | starvation (channel : Cfsm.Channel n) :
      TypeWaitsFor types channel →
      types.queues channel = [] →
      ¬ TypeMayAct (types.endpoints channel.sender) .send channel.receiver →
      TypeError types
  | deadlock :
      (∀ role, Local.Exposes (types.endpoints role) .end ∨
        ∃ peer, Local.Ready (types.endpoints role) .receive peer) →
      (∃ role peer, Local.Ready (types.endpoints role) .receive peer) →
      (∀ channel : Cfsm.Channel n,
        TypeWaitsFor types channel → types.queues channel = []) →
      TypeError types

private theorem waitsFor_of_receive {program after : Program} {peer : Fin n}
    {message : Message Label Value} (step : Step peer message .receive program after) :
    WaitsFor program peer := by
  generalize direction : Direction.receive = dir at step
  induction step with
  | send => cases direction
  | recv => exact ⟨_, .recv⟩
  | condTrue _ ih =>
    obtain ⟨inputs, front⟩ := ih direction
    exact ⟨inputs, .condTrue front⟩
  | condFalse _ ih =>
    obtain ⟨inputs, front⟩ := ih direction
    exact ⟨inputs, .condFalse front⟩
  | roll _ ih =>
    obtain ⟨inputs, front⟩ := ih direction
    exact ⟨inputs, .roll front⟩
  | unfold _ ih =>
    obtain ⟨inputs, front⟩ := ih direction
    exact ⟨inputs, .unfold front⟩

theorem waitsFor_of_type_ready (value : ∀ sort, Value sort) {program : Program} {type : L}
    {peer : Fin n} (typed : Typed program type) (ready : Local.Ready type .receive peer) :
    WaitsFor program peer := by
  obtain ⟨label, sorts, _, ready⟩ := ready
  obtain ⟨_, moves, _⟩ := typed.receive_ready
    (message := ⟨label, sorts, defaultPayload value sorts⟩) ready
  exact waitsFor_of_receive moves

private theorem local_type_run {before after : Program} {type : L}
    {trace : List (LocalAction (Fin n) Label Value)}
    (run : Run LocalAction.processStep trace before after) (typed : Typed before type) :
    ∃ residual, Run Scoped.Global.localStep (trace.map fun action =>
      (action.1, action.2.1, action.2.2.label, action.2.2.sorts)) type residual ∧ Typed after residual := by
  induction run generalizing type with
  | empty => exact ⟨_, .empty, typed⟩
  | cons move _ ih =>
    obtain ⟨_, step, next⟩ := Step.preservation move typed
    obtain ⟨_, remainder, result⟩ := ih next
    exact ⟨_, .cons step remainder, result⟩

theorem MayAct.typeMayAct {program : Program} {type : L} {direction : Direction} {peer : Fin n}
    (acts : MayAct program direction peer) (typed : Typed program type) : TypeMayAct type direction peer := by
  obtain ⟨_, _, _, _, run, step⟩ := acts
  obtain ⟨current, moves, typing⟩ := local_type_run run typed
  obtain ⟨_, advanced, _⟩ := step.preservation typing
  exact ⟨_, current, moves, _, _, _, advanced⟩

private theorem queues_empty_iff {network : Network} {types : Types}
    (typed : network.Implements types) (channel : Cfsm.Channel n) :
    network.queues channel = [] ↔ types.queues channel = [] := by
  rw [← typed.2 channel]
  simp

/-- A type error is a communication error for every well-typed implementation
of that configuration, with the same concrete messages after erasure. -/
theorem TypeError.process_error (value : ∀ sort, Value sort) {types : Types} {network : Network}
    (failed : TypeError types) (typed : network.Implements types) : Error network := by
  cases failed with
  | mismatch channel label sorts rest queued waiting refused =>
    obtain ⟨message, tail, atHead, signature, _⟩ := List.map_eq_cons_iff.mp ((typed.2 channel).trans queued)
    refine .mismatch channel message tail atHead
      (waitsFor_of_type_ready value (typed.1 channel.receiver) waiting) ?_
    intro next advances
    obtain ⟨residual, localStep, _⟩ := advances.preservation (typed.1 channel.receiver)
    have labels := congrArg Prod.fst signature
    have payload := congrArg Prod.snd signature
    change message.label = label at labels
    change message.sorts = sorts at payload
    exact refused residual (labels ▸ payload ▸ localStep)
  | orphan channel queued absent =>
    exact .orphan channel (fun empty => queued ((queues_empty_iff typed channel).mp empty))
      (fun acts => absent (acts.typeMayAct (typed.1 channel.receiver)))
  | starvation channel waited empty absent =>
    exact .starvation channel (waitsFor_of_type_ready value (typed.1 channel.receiver) waited)
      ((queues_empty_iff typed channel).mpr empty)
      (fun acts => absent (acts.typeMayAct (typed.1 channel.sender)))
  | deadlock blocked someWaiting empty =>
    refine .deadlock (fun role => ?_) ?_ (fun channel waiting => ?_)
    · rcases blocked role with done | ⟨peer, ready⟩
      · exact .inl ((typed.1 role).terminates done)
      · exact .inr ⟨peer, waitsFor_of_type_ready value (typed.1 role) ready⟩
    · obtain ⟨role, peer, ready⟩ := someWaiting
      exact ⟨role, peer, waitsFor_of_type_ready value (typed.1 role) ready⟩
    · exact (queues_empty_iff typed channel).mpr (empty channel (waiting.type_ready (typed.1 channel.receiver)))

/-- A reached configuration can be implemented with selected output
prunings at any roles. An error in that policy yields a counterexample
whose programs still implement the original types along the run. -/
theorem exists_error_replacement_of_pruned_type_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {original after : Types}
    {candidate : L} {trace : List (Scoped.Async.FifoEvent n Label SortName)}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original hole candidate) after)
    (policy : Scoped.Async.Endpoints n Label SortName)
    (prunes : ∀ role, policy role = after.endpoints role ∨ OutputPruning (after.endpoints role) (policy role))
    (failed : TypeError ⟨policy, after.queues⟩) :
    ∃ (context : Sync.Context n Label Value) (program : Program),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, defaultQueues value original⟩ := by
  let programs : Programs n Label Value := fun role => characteristic value (policy role)
  have typed (role : Fin n) : Typed (programs role) (after.endpoints role) := by
    rcases prunes role with same | narrowed
    · exact same ▸ characteristic_typed value (policy role)
    · exact narrowed.characteristic_typed value
  have followsPolicy : (⟨programs, defaultQueues value after⟩ : Network).Implements ⟨policy, after.queues⟩ :=
    ⟨fun role => characteristic_typed value (policy role), erase_defaultQueues value after⟩
  exact exists_error_replacement_of_fifo_run value valid live empty run typed (failed.process_error value followsPolicy)

/-- A type error reached after replacement suffices to construct a typed
process counterexample in the original live environment. -/
theorem exists_error_replacement_of_type_run [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {original after : Types}
    {candidate : L} {trace : List (Scoped.Async.FifoEvent n Label SortName)}
    (valid : ValidEndpoints original.endpoints) (live : TypeLive original)
    (empty : ∀ channel, channel.sender = hole → original.queues channel = [])
    (run : Run Scoped.Async.Configuration.step trace (replaceEndpoint original hole candidate) after)
    (failed : TypeError after) :
    ∃ (context : Sync.Context n Label Value) (program : Program),
      context.hole = hole ∧ Accepts context (defaultQueues value original) (original.endpoints hole) ∧
      Typed program candidate ∧ CanReachError ⟨context.plug program, defaultQueues value original⟩ :=
  exists_error_replacement_of_pruned_type_run value valid live empty run after.endpoints
    (fun _ => .inl rfl) failed

end Mpst.Process.Async
