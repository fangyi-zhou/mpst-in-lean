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

end Mpst.Process.Sync
