import Mpst.Scoped.Syntax.Guards

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type}

/-- A local type uses only peers distinct from the distinguished role. -/
def peersDistinct (hole : Fin n) : {depth : Nat} → Scoped.Local (Fin n) Label SortName depth → Prop :=
  fun {_} type => type.AllGuards (fun guard => hole ≠ guard.2)

/-- All alternative continuations avoid self-communication. -/
def alternativesPeersDistinct (hole : Fin n) :
    {depth : Nat} → Scoped.Branches (Direction × Fin n) Label SortName depth → Prop :=
  fun {_} rest => rest.AllGuards (fun guard => hole ≠ guard.2)

/-- A valid endpoint communicates with a different role and retains that
property after every local step. -/
theorem peersDistinct_step {hole peer : Fin n} {direction : Direction}
    {label : Label} {sorts : List SortName} {before after : Scoped.Local (Fin n) Label SortName depth}
    (valid : peersDistinct hole before) (step : Local.Step direction peer label sorts before after) :
    hole ≠ peer ∧ peersDistinct hole after :=
  step.allGuards valid

end Mpst.Scoped.Global
