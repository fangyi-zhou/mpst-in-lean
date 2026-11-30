import Mpst.Scoped.AsyncLocal

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type} {depth : Nat}

mutual
  /-- Every branch guard in a scoped term satisfies the given predicate. -/
  def Term.AllGuards (allowed : Guard → Prop) :
      {depth : Nat} → Term Guard Label SortName depth → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => body.AllGuards allowed
    | _, .branch guard _ _ first rest =>
      allowed guard ∧ first.AllGuards allowed ∧ rest.AllGuards allowed

  def Branches.AllGuards (allowed : Guard → Prop) :
      {depth : Nat} → Branches Guard Label SortName depth → Prop
    | _, .nil => True
    | _, .cons _ _ first rest => first.AllGuards allowed ∧ rest.AllGuards allowed
end

mutual
  private theorem Term.AllGuards.rename {allowed : Guard → Prop} :
      ∀ {source target} {type : Term Guard Label SortName source},
      type.AllGuards allowed → (f : Fin source → Fin target) → (type.rename f).AllGuards allowed
    | _, _, .end, _, _ => trivial
    | _, _, .var _, _, _ => trivial
    | _, _, .mu body, valid, _ => Term.AllGuards.rename (type := body) valid _
    | _, _, .branch _ _ _ first rest, valid, f =>
      ⟨valid.1, Term.AllGuards.rename (type := first) valid.2.1 f, Branches.AllGuards.rename (rest := rest) valid.2.2 f⟩

  private theorem Branches.AllGuards.rename {allowed : Guard → Prop} :
      ∀ {source target} {rest : Branches Guard Label SortName source},
      rest.AllGuards allowed → (f : Fin source → Fin target) → (rest.rename f).AllGuards allowed
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ _ first rest, valid, f =>
      ⟨Term.AllGuards.rename (type := first) valid.1 f, Branches.AllGuards.rename (rest := rest) valid.2 f⟩
end

mutual
  private theorem Term.AllGuards.substitute {allowed : Guard → Prop} :
      ∀ {source target : Nat} {type : Term Guard Label SortName source},
      type.AllGuards allowed → (sigma : Fin source → Term Guard Label SortName target) →
      (∀ index, (sigma index).AllGuards allowed) → (type.substitute sigma).AllGuards allowed
    | _, _, .end, _, _, _ => trivial
    | _, _, .var index, _, _, valid => valid index
    | _, _, .mu body, valid, sigma, all => by
      apply Term.AllGuards.substitute (type := body) valid
      intro index
      exact Fin.cases trivial (fun previous => Term.AllGuards.rename (all previous) Fin.succ) index
    | _, _, .branch _ _ _ first rest, valid, sigma, all =>
      ⟨valid.1, Term.AllGuards.substitute valid.2.1 sigma all,
        Branches.AllGuards.substitute valid.2.2 sigma all⟩

  private theorem Branches.AllGuards.substitute {allowed : Guard → Prop} :
      ∀ {source target : Nat} {rest : Branches Guard Label SortName source},
      rest.AllGuards allowed → (sigma : Fin source → Term Guard Label SortName target) →
      (∀ index, (sigma index).AllGuards allowed) → (rest.substitute sigma).AllGuards allowed
    | _, _, .nil, _, _, _ => trivial
    | _, _, .cons _ _ first rest, valid, sigma, all =>
      ⟨Term.AllGuards.substitute (type := first) valid.1 sigma all,
        Branches.AllGuards.substitute (rest := rest) valid.2 sigma all⟩
end

private theorem Term.AllGuards.unfold {allowed : Guard → Prop} {body : Term Guard Label SortName (depth + 1)}
    (valid : (Term.mu body).AllGuards allowed) : body.unfold.AllGuards allowed := by
  apply Term.AllGuards.substitute (type := body) valid
  intro index
  exact Fin.cases valid (fun _ => trivial) index

private theorem Branches.Selects.allGuards {allowed : Guard → Prop} {label : Label} {sorts : List SortName}
    {next : Term Guard Label SortName depth} {rest : Branches Guard Label SortName depth}
    (selected : rest.Selects label sorts next) (valid : rest.AllGuards allowed) :
    next.AllGuards allowed := by
  induction selected with
  | here => exact valid.1
  | there _ ih => exact ih valid.2

/-- Every local move obeys the guard predicate, including after unfolding
recursion, and leaves a continuation that still obeys it. -/
theorem Local.Step.allGuards {allowed : Direction × Role → Prop} {direction : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} {before after : Local Role Label SortName depth}
    (step : Local.Step direction peer label sorts before after) (valid : before.AllGuards allowed) :
    allowed (direction, peer) ∧ after.AllGuards allowed := by
  induction step with
  | selectHead => exact ⟨valid.1, valid.2.1⟩
  | selectTail selected => exact ⟨valid.1, selected.allGuards valid.2.2⟩
  | unfold _ ih => exact ih (valid.unfold)

local notation "L" => Local Role Label SortName
local notation "Move" => (Direction × Role × Label × List SortName)

private abbrev localMove (action : Move) : L depth → L depth → Prop :=
  Local.Step action.1 action.2.1 action.2.2.1 action.2.2.2

private abbrev Respects (type : L depth) (allowed : Direction × Role → Prop) : Prop :=
  ∀ {trace : List Move} {state next : L depth} {action : Move},
    Run localMove trace type state → localMove action state next → allowed (action.1, action.2.1)

private theorem respects_after_step {allowed : Direction × Role → Prop} {before after : L depth}
    {action : Move} (valid : Respects before allowed) (step : localMove action before after) :
    Respects after allowed :=
  fun run later => valid (.cons step run) later

private theorem respects_after_unfold {allowed : Direction × Role → Prop} {body : L (depth + 1)}
    (valid : Respects (.mu body) allowed) : Respects body.unfold allowed := by
  intro trace state next action run move
  cases run with
  | empty => exact valid .empty (Local.Step.unfold move)
  | cons step rest => exact valid (.cons (Local.Step.unfold step) rest) move

mutual
  private theorem guards_of_closed_instance (allowed : Direction × Role → Prop) :
      ∀ {source : Nat} (type : L source) (sigma : Fin source → L 0),
        Respects (type.substitute sigma) allowed → type.AllGuards allowed
    | _, .end, _, _ => trivial
    | _, .var _, _, _ => trivial
    | _, .mu body, sigma, valid => by
      have unfolds : Respects (body.substitute (liftSubstitution sigma)).unfold allowed :=
        respects_after_unfold valid
      rw [Term.unfold_liftSubstitution] at unfolds
      exact guards_of_closed_instance allowed body _ unfolds
    | _, .branch (direction, peer) label sorts first rest, sigma, valid => by
      have head : localMove (direction, peer, label, sorts)
          ((Term.branch (direction, peer) label sorts first rest).substitute sigma) (first.substitute sigma) :=
        .selectHead
      have tail {other payload next} (member : rest.Selects other payload next) :
          localMove (direction, peer, other, payload)
            ((Term.branch (direction, peer) label sorts first rest).substitute sigma) (next.substitute sigma) :=
        .selectTail (member.substitute sigma)
      exact ⟨valid .empty head,
        guards_of_closed_instance allowed first sigma (respects_after_step valid head),
        alternative_guards_of_closed_instance allowed rest sigma
          (fun _ _ _ member => respects_after_step valid (tail member))⟩

  private theorem alternative_guards_of_closed_instance (allowed : Direction × Role → Prop) :
      ∀ {source : Nat} (rest : Branches (Direction × Role) Label SortName source) (sigma : Fin source → L 0),
        (∀ label sorts next, rest.Selects label sorts next → Respects (next.substitute sigma) allowed) →
          rest.AllGuards allowed
    | _, .nil, _, _ => trivial
    | _, .cons label sorts next rest, sigma, valid =>
      ⟨guards_of_closed_instance allowed next sigma (valid label sorts next .here),
        alternative_guards_of_closed_instance allowed rest sigma
          (fun label sorts next member => valid label sorts next (.there member))⟩
end

/-- Every guard in a closed type is exercised by some finite local run.
Thus a predicate on reachable actions can be checked on the scoped syntax. -/
theorem Local.allGuards_of_reachable_steps {type : L 0} {allowed : Direction × Role → Prop}
    (valid : ∀ {trace : List Move} {state next : L 0} {action : Move},
      Run (fun a => Local.Step a.1 a.2.1 a.2.2.1 a.2.2.2) trace type state →
        Local.Step action.1 action.2.1 action.2.2.1 action.2.2.2 state next →
        allowed (action.1, action.2.1)) :
    type.AllGuards allowed := by
  apply guards_of_closed_instance allowed type Term.var
  rw [Term.substitute_var]
  intro trace state next action runs step
  exact @valid trace state next action runs step

end Mpst.Scoped
