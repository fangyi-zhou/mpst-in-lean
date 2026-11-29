import Mpst.Scoped.AsyncLocal

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type}

private abbrev L (n : Nat) (Label SortName : Type) := Scoped.Local (Fin n) Label SortName

mutual
  /-- A local type uses only peers distinct from the distinguished role. -/
  def peersDistinct (hole : Fin n) : {depth : Nat} → L n Label SortName depth → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => peersDistinct hole body
    | _, .branch (_, peer) _ _ first rest =>
      hole ≠ peer ∧ peersDistinct hole first ∧ alternativesPeersDistinct hole rest

  /-- All alternative continuations avoid self-communication. -/
  def alternativesPeersDistinct (hole : Fin n) :
      {depth : Nat} → Scoped.Branches (Direction × Fin n) Label SortName depth → Prop
    | _, .nil => True
    | _, .cons _ _ first rest => peersDistinct hole first ∧ alternativesPeersDistinct hole rest
end

mutual
  private theorem peersDistinct_rename (hole : Fin n) :
      ∀ {source target} {type : L n Label SortName source},
      peersDistinct hole type → (f : Fin source → Fin target) → peersDistinct hole (type.rename f)
    | _, _, .end, _, _ => trivial
    | _, _, .var _, _, _ => trivial
    | _, _, .mu body, valid, _ => peersDistinct_rename hole (type := body) valid _
    | _, _, .branch (_, peer) _ _ first rest, valid, f => by
      obtain ⟨different, firstValid, restValid⟩ := valid
      exact ⟨different, peersDistinct_rename hole firstValid f, alternativesPeersDistinct_rename hole restValid f⟩

  private theorem alternativesPeersDistinct_rename (hole : Fin n) :
      ∀ {source target} {rest : Scoped.Branches (Direction × Fin n) Label SortName source},
      alternativesPeersDistinct hole rest → (f : Fin source → Fin target) →
      alternativesPeersDistinct hole (rest.rename f)
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ _ first rest, valid, f => by
      obtain ⟨firstValid, restValid⟩ := valid
      exact ⟨peersDistinct_rename hole firstValid f, alternativesPeersDistinct_rename hole restValid f⟩
end

mutual
  private theorem peersDistinct_substitute (hole : Fin n) :
      ∀ {source target : Nat} {type : L n Label SortName source},
      peersDistinct hole type → (sigma : Fin source → L n Label SortName target) →
      (∀ index, peersDistinct hole (sigma index)) → peersDistinct hole (type.substitute sigma)
    | _, _, .end, _, _, _ => trivial
    | _, _, .var index, _, _, valid => valid index
    | _, _, .mu body, valid, sigma, all => by
      apply peersDistinct_substitute hole (type := body) valid
      intro index
      refine Fin.cases trivial (fun previous => ?_) index
      exact peersDistinct_rename hole (all previous) Fin.succ
    | _, _, .branch (direction, peer) label sorts first rest, valid, sigma, all => by
      obtain ⟨different, firstValid, restValid⟩ := valid
      exact ⟨different, peersDistinct_substitute hole firstValid sigma all,
        alternativesPeersDistinct_substitute hole restValid sigma all⟩

  private theorem alternativesPeersDistinct_substitute (hole : Fin n) :
      ∀ {source target : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName source},
      alternativesPeersDistinct hole rest → (sigma : Fin source → L n Label SortName target) →
      (∀ index, peersDistinct hole (sigma index)) → alternativesPeersDistinct hole (rest.substitute sigma)
    | _, _, .nil, _, _, _ => trivial
    | _, _, .cons label sorts first rest, valid, sigma, all => by
      obtain ⟨firstValid, restValid⟩ := valid
      exact ⟨peersDistinct_substitute hole firstValid sigma all,
        alternativesPeersDistinct_substitute hole restValid sigma all⟩
end

private theorem peersDistinct_unfold {hole : Fin n} {body : L n Label SortName (depth + 1)}
    (valid : peersDistinct hole (.mu body)) : peersDistinct hole body.unfold := by
  apply peersDistinct_substitute hole (type := body) valid
  intro index
  exact Fin.cases valid (fun _ => trivial) index

private theorem peersDistinct_selected {hole : Fin n} {label : Label} {sorts : List SortName}
    {next : L n Label SortName depth} {rest : Scoped.Branches (Direction × Fin n) Label SortName depth}
    (selected : rest.Selects label sorts next) (valid : alternativesPeersDistinct hole rest) :
    peersDistinct hole next := by
  induction selected with
  | here => exact valid.1
  | there _ ih => exact ih valid.2

/-- A valid endpoint communicates with a different role and retains that
property after every local step. -/
theorem peersDistinct_step {hole peer : Fin n} {direction : Direction}
    {label : Label} {sorts : List SortName} {before after : L n Label SortName depth}
    (valid : peersDistinct hole before) (step : Local.Step direction peer label sorts before after) :
    hole ≠ peer ∧ peersDistinct hole after := by
  induction step with
  | selectHead => exact ⟨valid.1, valid.2.1⟩
  | selectTail selected => exact ⟨valid.1, peersDistinct_selected selected valid.2.2⟩
  | unfold _ ih => exact ih (peersDistinct_unfold valid)

end Mpst.Scoped.Global
