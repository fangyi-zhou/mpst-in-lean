import Mpst.Process.Core.Head

namespace Mpst.Process

variable {Role Label SortName : Type} {Value : SortName → Type}

def defaultPayload (value : ∀ sort, Value sort) : (sorts : List SortName) → Payload Value sorts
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

mutual
  /-- Select a single output at each send, preserving input menus and
  the lexical bindings of recursive variables. -/
  inductive OutputPruning : {depth : Nat} →
      Scoped.Local Role Label SortName depth → Scoped.Local Role Label SortName depth → Prop where
    | end : OutputPruning .end .end
    | var : OutputPruning (.var index) (.var index)
    | mu : OutputPruning source policy → OutputPruning (.mu source) (.mu policy)
    | send : (Scoped.Branches.cons firstLabel firstSorts first rest).Selects label sorts selected →
        OutputPruning selected policy →
        OutputPruning (.branch (.send, peer) firstLabel firstSorts first rest)
          (.branch (.send, peer) label sorts policy .nil)
    | receive : OutputPruning first policy → OutputMenuPruning rest policies →
        OutputPruning (.branch (.receive, peer) label sorts first rest)
          (.branch (.receive, peer) label sorts policy policies)

  inductive OutputMenuPruning : {depth : Nat} →
      Scoped.Branches (Direction × Role) Label SortName depth →
        Scoped.Branches (Direction × Role) Label SortName depth → Prop where
    | nil : OutputMenuPruning .nil .nil
    | cons : OutputPruning first policy → OutputMenuPruning rest policies →
        OutputMenuPruning (.cons label sorts first rest) (.cons label sorts policy policies)
end

mutual
  /-- The characteristic process for a syntax-directed output pruning
  also implements the original type. -/
  theorem OutputPruning.characteristic_typed (value : ∀ sort, Value sort) :
      ∀ {depth : Nat} {source policy : Scoped.Local Role Label SortName depth},
        OutputPruning source policy → Typed (characteristic value policy) source
    | _, _, _, .end => .stop
    | _, _, _, .var => .var
    | _, _, _, .mu inside => .mu (OutputPruning.characteristic_typed value inside)
    | _, _, _, .send selects inside => .send selects (OutputPruning.characteristic_typed value inside)
    | _, _, _, .receive first rest =>
      .recv (.cons (fun _ => OutputPruning.characteristic_typed value first)
        (OutputMenuPruning.characteristic_typed value rest))

  private theorem OutputMenuPruning.characteristic_typed (value : ∀ sort, Value sort) :
      ∀ {depth : Nat} {source policy : Scoped.Branches (Direction × Role) Label SortName depth},
        OutputMenuPruning source policy → TypedInputs (characteristicInputs value policy) source
    | _, _, _, .nil => .nil
    | _, _, _, .cons first rest =>
      .cons (fun _ => OutputPruning.characteristic_typed value first)
        (OutputMenuPruning.characteristic_typed value rest)
end

variable {depth : Nat}

local notation "L" => Scoped.Local Role Label SortName depth
local notation "P" => Proc Role Label Value depth

private theorem receive_menu_with_tail (value : ∀ sort, Value sort)
    {label : Label} {sorts : List SortName} {payload : Payload Value sorts}
    {types : Scoped.Branches (Direction × Role) Label SortName depth}
    {tailType : L} {tail : P} (typed : Typed tail tailType)
    (selected : Scoped.Branches.Selects label sorts tailType types) :
    ∃ inputs, TypedInputs inputs types ∧ Inputs.Selects ⟨label, sorts, payload⟩ tail inputs := by
  induction selected with
  | here =>
    exact ⟨_, .cons (fun _ => typed) (characteristicInputs_typed value _),
      .here (Value := Value) (sorts := sorts) (continuation := fun _ => tail) (payload := payload)⟩
  | there _ ih =>
    obtain ⟨inputs, aligned, action⟩ := ih
    exact ⟨_, .cons (fun _ => characteristic_typed value _) aligned, .there action⟩

private theorem realizes_head_step (value : ∀ sort, Value sort) {peer : Role}
    {direction : Direction} {message : Message Label Value} {type after : L}
    {continuation : P} (typed : Typed continuation after)
    (move : Scoped.Local.HeadStep direction peer message.label message.sorts type after) :
    ∃ program, Typed program type ∧ Step peer message direction program continuation := by
  cases move with
  | select selection =>
    cases direction with
    | send => exact ⟨_, .send selection typed, .send⟩
    | receive =>
      obtain ⟨_, aligned, received⟩ := receive_menu_with_tail value typed selection (payload := message.payload)
      exact ⟨_, .recv aligned, .recv received⟩

/-- A requested local action can be implemented before a given continuation.
Other receive branches use the canonical inhabitant. Each recursive
unfolding is reflected by a roll, so the program retains its original type. -/
theorem realize_step (value : ∀ sort, Value sort) {peer : Role} {direction : Direction}
    {message : Message Label Value} {type after : L}
    {continuation : P} (typed : Typed continuation after)
    (move : Scoped.Local.Step direction peer message.label message.sorts type after) :
    ∃ program, Typed program type ∧ Step peer message direction program continuation := by
  obtain ⟨_, visible, headMove⟩ := move.exposes
  have seed := realizes_head_step value typed headMove
  clear move headMove
  induction visible with
  | «end» | branch => exact seed
  | unfold _ ih =>
    obtain ⟨_, program, action⟩ := ih seed
    exact ⟨_, .roll program, .roll action⟩

/-- Runtime values are included in a script so peers can realize the same
rendezvous independently. -/
abbrev LocalAction (Role Label : Type) {SortName : Type} (Value : SortName → Type) :=
  Direction × Role × Message Label Value

def LocalAction.typeStep (action : LocalAction Role Label Value) (before after : L) : Prop :=
  Scoped.Local.Step action.1 action.2.1 action.2.2.label action.2.2.sorts before after

def LocalAction.processStep (action : LocalAction Role Label Value) (before after : P) : Prop :=
  Step action.2.1 action.2.2 action.1 before after

theorem realize_run (value : ∀ sort, Value sort) {trace : List (LocalAction Role Label Value)}
    {before after : L} {continuation : P} (typed : Typed continuation after)
    (moves : Run LocalAction.typeStep trace before after) :
    ∃ program, Typed program before ∧ Run LocalAction.processStep trace program continuation := by
  induction moves with
  | empty => exact ⟨continuation, typed, .empty⟩
  | cons first _ ih =>
    obtain ⟨_, middleTyped, remainder⟩ := ih typed
    obtain ⟨_, beforeTyped, action⟩ := realize_step value middleTyped (move := first)
    exact ⟨_, beforeTyped, .cons action remainder⟩

end Mpst.Process
