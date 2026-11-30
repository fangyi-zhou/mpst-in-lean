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

end Mpst.Scoped
