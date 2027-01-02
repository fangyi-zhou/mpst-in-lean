import Mpst.Process.Core.Syntax
import Mpst.Scoped.Async.Local

namespace Mpst.Process

open Scoped (Branches)

variable {Role Label SortName : Type} {Value : SortName → Type}

local notation "P" => Proc Role Label Value
local notation "I" => Inputs Role Label Value
local notation "L" => Scoped.Local Role Label SortName
local notation "Alts" => Branches (Direction × Role) Label SortName

mutual
  /-- Outputs implement a selected alternative. Inputs accept the entire menu,
  and each receive continuation must be typed for every value of its payload. -/
  inductive Typed : {depth : Nat} → P depth → L depth → Prop where
    | stop : Typed .stop .end
    | send :
        Branches.Selects message.label message.sorts nextType (.cons label sorts first rest) →
        Typed next nextType →
        Typed (.send peer message next) (.branch (.send, peer) label sorts first rest)
    | recv :
        TypedInputs inputs (.cons label sorts first rest) →
        Typed (.recv peer inputs) (.branch (.receive, peer) label sorts first rest)
    | cond : Typed yes type → Typed no type → Typed (.cond test yes no) type
    | mu : Typed body typeBody → Typed (.mu body) (.mu typeBody)
    | roll : Typed program (Scoped.Term.unfold typeBody) → Typed (.roll program) (.mu typeBody)
    | var : Typed (.var index) (.var index)

  inductive TypedInputs : {depth : Nat} → I depth → Alts depth → Prop where
    | nil : TypedInputs .nil .nil
    | cons {depth : Nat} {sorts : List SortName}
        {next : Payload Value sorts → P depth} {nextType : L depth}
        {rest : I depth} {restTypes : Alts depth} :
        (∀ payload, Typed (next payload) nextType) →
        TypedInputs rest restTypes →
        TypedInputs (.cons label sorts next rest) (.cons label sorts nextType restTypes)
end

variable {source target depth : Nat}

/-- A certified program can be constructed directly in Lean at its local type. -/
def Endpoint (Value : SortName → Type) (type : Scoped.Local Role Label SortName 0) :=
  { program : Proc Role Label Value 0 // Typed program type }

private theorem rename_selection {label : Label} {sorts : List SortName}
    {next : L source} {rest : Alts source}
    (selected : Branches.Selects label sorts next rest) (f : Fin source → Fin target) :
    Branches.Selects label sorts (next.rename f) (rest.rename f) := by
  induction selected with
  | here => exact .here
  | there _ ih => exact .there ih

mutual
  theorem Typed.rename : ∀ {source target : Nat} {program : P source} {type : L source},
      Typed program type → (f : Fin source → Fin target) →
      Typed (program.rename f) (type.rename f)
    | _, _, _, _, .stop, _ => .stop
    | _, _, _, _, .send selected typed, f => .send (rename_selection selected f) (typed.rename f)
    | _, _, _, _, .recv typed, f => .recv (typed.rename f)
    | _, _, _, _, .cond yes no, f => .cond (yes.rename f) (no.rename f)
    | _, _, _, _, .mu body, f => .mu (body.rename (Scoped.liftRenaming f))
    | _, _, _, _, .roll typed, f => .roll (by
        rw [← Scoped.Term.rename_unfold]
        exact typed.rename f)
    | _, _, _, _, .var, _ => .var

  theorem TypedInputs.rename : ∀ {source target : Nat} {inputs : I source} {types : Alts source},
      TypedInputs inputs types → (f : Fin source → Fin target) →
      TypedInputs (inputs.rename f) (types.rename f)
    | _, _, _, _, .nil, _ => .nil
    | _, _, _, _, .cons next rest, f => .cons (fun payload => (next payload).rename f) (rest.rename f)
end

private theorem lift_typed {sigma : Fin source → P target} {sigmaType : Fin source → L target}
    (related : ∀ index, Typed (sigma index) (sigmaType index)) (index : Fin (source + 1)) :
    Typed (Proc.liftSubstitution sigma index) (Scoped.liftSubstitution sigmaType index) :=
  Fin.cases Typed.var (fun outer => (related outer).rename Fin.succ) index

mutual
  theorem Typed.substitute : ∀ {source target : Nat} {program : P source} {type : L source},
      Typed program type → {sigma : Fin source → P target} → {sigmaType : Fin source → L target} →
      (∀ index, Typed (sigma index) (sigmaType index)) →
      Typed (program.substitute sigma) (type.substitute sigmaType)
    | _, _, _, _, .stop, _, _, _ => .stop
    | _, _, _, _, .send selected typed, _, sigmaType, related =>
        .send (selected.substitute sigmaType) (typed.substitute related)
    | _, _, _, _, .recv typed, _, _, related => .recv (typed.substitute related)
    | _, _, _, _, .cond yes no, _, _, related =>
        .cond (yes.substitute related) (no.substitute related)
    | _, _, _, _, .mu body, _, _, related => .mu (body.substitute (lift_typed related))
    | _, _, _, _, .roll typed, _, _, related => .roll (by
        rw [← Scoped.Term.substitute_unfold]
        exact typed.substitute related)
    | _, _, _, _, @Typed.var _ _ _ _ _ index, _, _, related => related index

  theorem TypedInputs.substitute : ∀ {source target : Nat} {inputs : I source} {types : Alts source},
      TypedInputs inputs types → {sigma : Fin source → P target} → {sigmaType : Fin source → L target} →
      (∀ index, Typed (sigma index) (sigmaType index)) →
      TypedInputs (inputs.substitute sigma) (types.substitute sigmaType)
    | _, _, _, _, .nil, _, _, _ => .nil
    | _, _, _, _, .cons next rest, _, _, related =>
        .cons (fun payload => (next payload).substitute related) (rest.substitute related)
end

theorem Typed.unfold {body : P (depth + 1)} {typeBody : L (depth + 1)}
    (typed : Typed body typeBody) : Typed body.unfold typeBody.unfold :=
  typed.substitute (Fin.cases (.mu typed) (fun _ => .var))

private theorem selection_step {peer : Role} {direction : Direction}
    {label firstLabel : Label} {sorts firstSorts : List SortName}
    {first next : L depth} {rest : Alts depth}
    (selected : Branches.Selects label sorts next (.cons firstLabel firstSorts first rest)) :
    Scoped.Local.Step direction peer label sorts (.branch (direction, peer) firstLabel firstSorts first rest) next := by
  cases selected with
  | here => exact .selectHead
  | there selected => exact .selectTail selected

theorem TypedInputs.select {message : Message Label Value} {next : P depth}
    {inputs : I depth} {types : Alts depth}
    (selected : Inputs.Selects message next inputs) (typed : TypedInputs inputs types) :
    ∃ nextType, Branches.Selects message.label message.sorts nextType types ∧ Typed next nextType := by
  induction selected generalizing types with
  | here =>
    cases typed with
    | cons first _ => exact ⟨_, .here, first _⟩
  | there _ ih =>
    cases typed with
    | cons _ rest =>
      obtain ⟨_, thenType, derivation⟩ := ih rest
      exact ⟨_, .there thenType, derivation⟩

/-- A communication advances the local type after erasing the values in its
event, and the residual process implements that residual type. -/
theorem Step.preservation {peer : Role} {message : Message Label Value} {direction : Direction}
    {before after : P depth} {type : L depth}
    (step : Step peer message direction before after) (typed : Typed before type) :
    ∃ nextType, Scoped.Local.Step direction peer message.label message.sorts type nextType ∧ Typed after nextType := by
  induction step generalizing type with
  | send =>
    cases typed with
    | send selected next => exact ⟨_, selection_step selected, next⟩
  | recv selected =>
    cases typed with
    | recv inputs =>
      obtain ⟨_, next, derivation⟩ := inputs.select selected
      exact ⟨_, selection_step next, derivation⟩
  | condTrue _ ih =>
    cases typed with
    | cond yes _ => exact ih yes
  | condFalse _ ih =>
    cases typed with
    | cond _ no => exact ih no
  | roll _ ih =>
    cases typed with
    | roll body =>
      obtain ⟨_, move, derivation⟩ := ih body
      exact ⟨_, .unfold move, derivation⟩
  | unfold _ ih =>
    cases typed with
    | mu body =>
      obtain ⟨_, move, derivation⟩ := ih body.unfold
      exact ⟨_, .unfold move, derivation⟩

end Mpst.Process
