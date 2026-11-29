import Mpst.Process.SyncProjection
import Mpst.Process.Characteristic
import Mpst.Scoped.CharacteristicProjection
import Mpst.Scoped.CharacteristicRounds

namespace Mpst.Process.Sync

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

/-- A characteristic global protocol supplies a well-typed, safe context.
The role at the hole retains its original local type. -/
theorem exists_characteristic_context [DecidableEq Label]
    {hole : Fin n} {type : Scoped.Local (Fin n) Label SortName 0}
    {global : Scoped.Global (Fin n) Label SortName 0}
    (encoded : Scoped.Global.characteristic hole type = some global)
    (guarded : type.guarded) (distinct : type.distinctLabels)
    (defaultValue : ∀ sort, Value sort) :
    ∃ context : Context n Label Value, context.hole = hole ∧ context.Accepts type := by
  obtain ⟨endpoints, atHole, _, compatible⟩ :=
    Scoped.Global.characteristic_configuration encoded guarded distinct
  let context : Context n Label Value := ⟨hole, fun role _ => characteristic defaultValue (endpoints role)⟩
  exact ⟨context, rfl, endpoints, atHole, typeSafe_of_projection compatible,
    fun role _ => characteristic_typed defaultValue (endpoints role)⟩

/-- A prescribed rendezvous of local types can be realized by processes with
the chosen continuation at each participant. -/
theorem realize_rendezvous (defaultValue : ∀ sort, Value sort)
    {action : Action n Label Value} {before after : Scoped.Async.Endpoints n Label SortName}
    {continuation : Programs n Label Value} (typed : AllTyped continuation after)
    (move : typeStep action.erase before after) :
    ∃ programs, AllTyped programs before ∧ step action programs continuation := by
  obtain ⟨sender, senderTyped, send⟩ := realize_step defaultValue (typed action.1.sender)
    (message := action.2) (move := move.send)
  obtain ⟨receiver, receiverTyped, receive⟩ := realize_step defaultValue (typed action.1.receiver)
    (message := action.2) (move := move.receive)
  let programs : Programs n Label Value := fun role =>
    if role = action.1.sender then sender
    else if role = action.1.receiver then receiver
    else continuation role
  have atSender : programs action.1.sender = sender := by simp [programs]
  have atReceiver : programs action.1.receiver = receiver := by simp [programs, action.1.distinct.symm]
  have idle (role : Fin n) (notSender : role ≠ action.1.sender) (notReceiver : role ≠ action.1.receiver) :
      continuation role = programs role := by simp [programs, notSender, notReceiver]
  refine ⟨programs, ?_, ⟨atSender.symm ▸ send, atReceiver.symm ▸ receive, idle⟩⟩
  intro role
  by_cases senderHere : role = action.1.sender
  · subst role
    exact atSender.symm ▸ senderTyped
  by_cases receiverHere : role = action.1.receiver
  · subst role
    exact atReceiver.symm ▸ receiverTyped
  rw [← idle role senderHere receiverHere, ← move.idle role senderHere receiverHere]
  exact typed role

theorem realize_rendezvous_run (defaultValue : ∀ sort, Value sort)
    {trace : List (Action n Label Value)} {before after : Scoped.Async.Endpoints n Label SortName}
    {continuation : Programs n Label Value} (typed : AllTyped continuation after)
    (moves : Run (fun action => typeStep action.erase) trace before after) :
    ∃ programs, AllTyped programs before ∧ Run step trace programs continuation := by
  induction moves with
  | empty => exact ⟨continuation, typed, .empty⟩
  | cons move _ ih =>
    obtain ⟨_, middleTyped, remainder⟩ := ih typed
    obtain ⟨_, firstTyped, action⟩ := realize_rendezvous defaultValue middleTyped move
    exact ⟨_, firstTyped, .cons action remainder⟩

open Scoped (Global)

local notation "Ts" => Scoped.Async.Endpoints n Label SortName
local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "Comm" => Communication (Fin n) Label SortName

def TypeAction.ofCommunication (action : Comm) : TypeAction n Label SortName :=
  (⟨action.sender, action.receiver, action.distinct⟩, action.label, action.payloads)

/-- If each participant can execute its part of a communication trace, the
type network executes that trace by rendezvous. -/
theorem typeRun_of_role_runs {trace : List Comm} {before after : Ts}
    (eachRole : ∀ role, Run Global.localStep (Global.traceAt role trace) (before role) (after role)) :
    Run typeStep (trace.map TypeAction.ofCommunication) before after := by
  induction trace generalizing before with
  | nil =>
    have same : before = after := by
      funext role
      have quiet := eachRole role
      generalize before role = start at quiet ⊢
      cases quiet
      rfl
    subst after
    exact .empty
  | cons action trace ih =>
    classical
    have advance (role : Fin n) : ∃ localType : L,
        (match Global.atRole role action with
        | none => localType = before role
        | some observed => Global.localStep observed (before role) localType) ∧
        Run Global.localStep (Global.traceAt role trace) localType (after role) := by
      have path := eachRole role
      change Run Global.localStep ((action :: trace).filterMap (Global.atRole role)) _ _ at path
      cases occurs : Global.atRole role action with
      | none =>
        simp only [List.filterMap_cons, occurs] at path
        exact ⟨before role, rfl, path⟩
      | some event =>
        simp only [List.filterMap_cons, occurs] at path
        cases path with
        | cons move remainder => exact ⟨_, move, remainder⟩
    let middle : Ts := fun role => Classical.choose (advance role)
    have decided (role : Fin n) :
        (match Global.atRole role action with
        | none => middle role = before role
        | some observed => Global.localStep observed (before role) (middle role)) ∧
        Run Global.localStep (Global.traceAt role trace) (middle role) (after role) :=
      Classical.choose_spec (advance role)
    have sent := (decided action.sender).1
    have received := (decided action.receiver).1
    simp only [Global.atRole, ite_true] at sent
    simp only [Global.atRole, ite_eq_right action.distinct.symm, ite_true] at received
    refine .cons (middle := middle) ?_ (ih (fun role => (decided role).2))
    refine ⟨?_, ?_, ?_⟩
    · change Scoped.Local.Step .send action.receiver action.label action.payloads
        (before action.sender) (middle action.sender)
      exact sent
    · change Scoped.Local.Step .receive action.sender action.label action.payloads
        (before action.receiver) (middle action.receiver)
      exact received
    · intro role notSender notReceiver
      change role ≠ action.sender at notSender
      change role ≠ action.receiver at notReceiver
      have idle := (decided role).1
      simpa only [Global.atRole, ite_eq_right notSender, ite_eq_right notReceiver] using idle

def replaceEndpoint (types : Ts) (hole : Fin n) (type : L) : Ts :=
  fun role => if role = hole then type else types role

/-- Execute the selected characteristic round with a replacement at the
hole. The peers reach the characteristic projections of the expected
continuation, and the hole reaches its own continuation. -/
theorem characteristic_rendezvous_round {hole peer : Fin n} {direction : Direction}
    {label : Label} {sorts : List SortName} {source nextSource candidate nextCandidate : L} {types : Ts}
    {global : Scoped.Global (Fin n) Label SortName 0}
    (encoded : Global.characteristic hole source = some global)
    (projected : ∀ role, Global.characteristicEndpoint hole role source = some (types role))
    (expected : Scoped.Local.Step direction peer label sorts source nextSource)
    (actual : Scoped.Local.Step direction peer label sorts candidate nextCandidate) :
    ∃ (nextGlobal : Scoped.Global (Fin n) Label SortName 0) (nextTypes : Ts) (trace : List (TypeAction n Label SortName)),
      Global.characteristic hole nextSource = some nextGlobal ∧
      (∀ role, Global.characteristicEndpoint hole role nextSource = some (nextTypes role)) ∧
      Run typeStep trace (replaceEndpoint types hole candidate) (replaceEndpoint nextTypes hole nextCandidate) := by
  classical
  obtain ⟨distinct, nextGlobal, nextEncoded, _⟩ := Global.characteristic_step hole expected encoded
  let nextTypes : Ts := fun role =>
    Classical.choose (Global.characteristicEndpoint_defined (role := role) nextEncoded)
  have nextProjection (role : Fin n) : Global.characteristicEndpoint hole role nextSource = some (nextTypes role) :=
    Classical.choose_spec (Global.characteristicEndpoint_defined (role := role) nextEncoded)
  let trace := Global.roundTrace hole direction peer distinct label sorts
  refine ⟨nextGlobal, nextTypes, trace.map TypeAction.ofCommunication, nextEncoded,
    nextProjection, typeRun_of_role_runs (trace := trace) ?_⟩
  intro role
  by_cases atHole : role = hole
  · subst role
    simp only [trace, Global.traceAt_round_hole (distinct := distinct), replaceEndpoint, ite_true]
    exact .cons actual .empty
  · have projectedHere := projected role
    rw [Global.characteristicEndpoint_agrees (role := role) encoded] at projectedHere
    obtain ⟨_, next, path⟩ := Global.characteristicPeer_round (distinct := distinct) expected projectedHere
    have again := nextProjection role
    rw [Global.characteristicEndpoint_agrees (role := role) nextEncoded, next] at again
    obtain rfl := Option.some.inj again
    simpa only [replaceEndpoint, ite_eq_right atHole] using path

end Mpst.Process.Sync
