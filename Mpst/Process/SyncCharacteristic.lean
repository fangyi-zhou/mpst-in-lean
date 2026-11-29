import Mpst.Process.SyncProjection
import Mpst.Process.Characteristic
import Mpst.Scoped.CharacteristicProjection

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

end Mpst.Process.Sync
