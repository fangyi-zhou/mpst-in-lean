import Mpst.Process.Typing

namespace Mpst.Process

variable {Role Label SortName : Type} {Value : SortName → Type}

private def defaultPayload (value : ∀ sort, Value sort) : (sorts : List SortName) → Payload Value sorts
  | [] => ()
  | sort :: sorts => (value sort, defaultPayload value sorts)

mutual
  /-- A canonical inhabitant takes the first output and handles every input.
  Recursion variables and binders are preserved. -/
  def characteristic (value : ∀ sort, Value sort) :
      {depth : Nat} → Scoped.Local Role Label SortName depth → Proc Role Label Value depth
    | _, .end => .stop
    | _, .var index => .var index
    | _, .mu body => .mu (characteristic value body)
    | _, .branch (.send, peer) label sorts next _ =>
      .send peer ⟨label, sorts, defaultPayload value sorts⟩ (characteristic value next)
    | _, .branch (.receive, peer) label sorts next rest =>
      .recv peer (.cons label sorts (fun _ => characteristic value next) (characteristicInputs value rest))

  private def characteristicInputs (value : ∀ sort, Value sort) :
      {depth : Nat} → Scoped.Branches (Direction × Role) Label SortName depth → Inputs Role Label Value depth
    | _, .nil => .nil
    | _, .cons label sorts next rest =>
      .cons label sorts (fun _ => characteristic value next) (characteristicInputs value rest)
end

mutual
  theorem characteristic_typed (value : ∀ sort, Value sort) :
      ∀ {depth : Nat} (type : Scoped.Local Role Label SortName depth), Typed (characteristic value type) type
    | _, .end => .stop
    | _, .var _ => .var
    | _, .mu body => .mu (characteristic_typed value body)
    | _, .branch (.send, _) _ _ next _ => .send .here (characteristic_typed value next)
    | _, .branch (.receive, _) _ _ next rest =>
      .recv (.cons (fun _ => characteristic_typed value next) (characteristicInputs_typed value rest))

  private theorem characteristicInputs_typed (value : ∀ sort, Value sort) :
      ∀ {depth : Nat} (types : Scoped.Branches (Direction × Role) Label SortName depth),
      TypedInputs (characteristicInputs value types) types
    | _, .nil => .nil
    | _, .cons _ _ next rest =>
      .cons (fun _ => characteristic_typed value next) (characteristicInputs_typed value rest)
end

end Mpst.Process
