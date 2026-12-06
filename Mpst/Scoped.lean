namespace Mpst.Scoped

/- The branch spine is mutual with the term so its recursive fields share the
   scope index. A nested `List (Term ... depth)` is rejected by Lean's kernel. -/
mutual
  /-- A session type in a context with `depth` enclosing recursion binders. -/
  inductive Term (Guard Label SortName : Type) : Nat → Type where
    | end {depth : Nat} : Term Guard Label SortName depth
    | branch {depth : Nat} (guard : Guard) (label : Label) (sorts : List SortName)
        (next : Term Guard Label SortName depth) (rest : Branches Guard Label SortName depth) :
        Term Guard Label SortName depth
    | mu {depth : Nat} (body : Term Guard Label SortName (depth + 1)) :
        Term Guard Label SortName depth
    | var {depth : Nat} (index : Fin depth) : Term Guard Label SortName depth

  inductive Branches (Guard Label SortName : Type) : Nat → Type where
    | nil {depth : Nat} : Branches Guard Label SortName depth
    | cons {depth : Nat} (label : Label) (sorts : List SortName)
        (next : Term Guard Label SortName depth) (rest : Branches Guard Label SortName depth) :
        Branches Guard Label SortName depth
end

deriving instance DecidableEq for Term, Branches
deriving instance Repr for Term, Branches

structure Channel (Role : Type) where
  sender : Role
  receiver : Role
  distinct : sender ≠ receiver
  deriving DecidableEq, Repr

abbrev Global (Role Label SortName : Type) := Term (Channel Role) Label SortName

variable {Guard Label SortName : Type} {source target : Nat}

def Branches.labels : {depth : Nat} → Branches Guard Label SortName depth → List Label
  | _, .nil => []
  | _, .cons label _ _ rest => label :: rest.labels

def liftRenaming (f : Fin source → Fin target) : Fin (source + 1) → Fin (target + 1) :=
  Fin.cases 0 (fun index => (f index).succ)

mutual
  /-- Rename free indices, lifting the renaming at each binder. -/
  def Term.rename : {source target : Nat} → (Fin source → Fin target) →
      Term Guard Label SortName source → Term Guard Label SortName target
    | _, _, _, .end => .end
    | _, _, f, .branch guard label sorts next rest =>
      .branch guard label sorts (next.rename f) (rest.rename f)
    | _, _, f, .mu body => .mu (body.rename (liftRenaming f))
    | _, _, f, .var index => .var (f index)

  def Branches.rename : {source target : Nat} → (Fin source → Fin target) →
      Branches Guard Label SortName source → Branches Guard Label SortName target
    | _, _, _, .nil => .nil
    | _, _, f, .cons label sorts next rest => .cons label sorts (next.rename f) (rest.rename f)
end

def liftSubstitution (f : Fin source → Term Guard Label SortName target) :
    Fin (source + 1) → Term Guard Label SortName (target + 1) :=
  Fin.cases (.var 0) (fun index => (f index).rename Fin.succ)

mutual
  /-- Capture-avoiding substitution. The result's depth is part of its type. -/
  def Term.substitute : {source target : Nat} → (Fin source → Term Guard Label SortName target) →
      Term Guard Label SortName source → Term Guard Label SortName target
    | _, _, _, .end => .end
    | _, _, f, .branch guard label sorts next rest =>
      .branch guard label sorts (next.substitute f) (rest.substitute f)
    | _, _, f, .mu body => .mu (body.substitute (liftSubstitution f))
    | _, _, f, .var index => f index

  def Branches.substitute : {source target : Nat} → (Fin source → Term Guard Label SortName target) →
      Branches Guard Label SortName source → Branches Guard Label SortName target
    | _, _, _, .nil => .nil
    | _, _, f, .cons label sorts next rest => .cons label sorts (next.substitute f) (rest.substitute f)
end

/-- A scoped unfolding preserves the surrounding context. -/
def Term.unfold (body : Term Guard Label SortName (source + 1)) :
    Term Guard Label SortName source :=
  body.substitute (Fin.cases (.mu body) .var)

end Mpst.Scoped
