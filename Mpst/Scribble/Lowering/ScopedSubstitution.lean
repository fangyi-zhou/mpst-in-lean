import Mpst.Scribble.Lowering.ScopedControl
import Mpst.Scoped.Syntax.Substitution

namespace Mpst.Scribble

open Mpst.Scoped

variable {ρ : Type}

mutual
  def ScopedControl.rename : {a b : Nat} → (Fin a → Fin b) → ScopedControl ρ a → ScopedControl ρ b
    | _, _, _, .stop => .stop
    | _, _, rho, .transfer action next => .transfer action (next.rename rho)
    | _, _, rho, .choice channel label sorts next rest =>
      .choice channel label sorts (next.rename rho) (rest.rename rho)
    | _, _, rho, .recursion body => .recursion (body.rename (liftRenaming rho))
    | _, _, rho, .jump index => .jump (rho index)

  def ScopedControlBranches.rename : {a b : Nat} → (Fin a → Fin b) →
      ScopedControlBranches ρ a → ScopedControlBranches ρ b
    | _, _, _, .nil => .nil
    | _, _, rho, .cons label sorts next rest => .cons label sorts (next.rename rho) (rest.rename rho)
end

mutual
  theorem ScopedControl.encode_rename : ∀ {a b : Nat} (term : ScopedControl ρ a) (rho : Fin a → Fin b),
      (term.rename rho).encode = term.encode.rename rho
    | _, _, .stop, _ => rfl
    | _, _, .jump _, _ => rfl
    | _, _, .transfer _ next, _ => by
      simp only [ScopedControl.rename, ScopedControl.encode, Term.rename, Branches.rename,
        ScopedControl.encode_rename next]
    | _, _, .choice _ _ _ next rest, _ => by
      simp only [ScopedControl.rename, ScopedControl.encode, Term.rename,
        ScopedControl.encode_rename next, ScopedControlBranches.encode_rename rest]
    | _, _, .recursion body, _ => by
      simp only [ScopedControl.rename, ScopedControl.encode, Term.rename, ScopedControl.encode_rename body]

  theorem ScopedControlBranches.encode_rename : ∀ {a b : Nat} (rest : ScopedControlBranches ρ a)
      (rho : Fin a → Fin b), (rest.rename rho).encode = rest.encode.rename rho
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [ScopedControlBranches.rename, ScopedControlBranches.encode, Branches.rename,
        ScopedControl.encode_rename next, ScopedControlBranches.encode_rename rest]
end

private def liftControlSubstitution {a b : Nat} (sigma : Fin a → ScopedControl ρ b) :
    Fin (a + 1) → ScopedControl ρ (b + 1) :=
  Fin.cases (.jump 0) (fun index => (sigma index).rename Fin.succ)

private theorem encode_lift {a b : Nat} (sigma : Fin a → ScopedControl ρ b) :
    (fun index => (liftControlSubstitution sigma index).encode) =
      liftSubstitution (fun index => (sigma index).encode) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · rfl
  · simp [liftControlSubstitution, ScopedControl.encode_rename]

mutual
  def ScopedControl.substitute : {a b : Nat} → (Fin a → ScopedControl ρ b) →
      ScopedControl ρ a → ScopedControl ρ b
    | _, _, _, .stop => .stop
    | _, _, sigma, .transfer action next => .transfer action (next.substitute sigma)
    | _, _, sigma, .choice channel label sorts next rest =>
      .choice channel label sorts (next.substitute sigma) (rest.substitute sigma)
    | _, _, sigma, .recursion body => .recursion (body.substitute (liftControlSubstitution sigma))
    | _, _, sigma, .jump index => sigma index

  def ScopedControlBranches.substitute : {a b : Nat} → (Fin a → ScopedControl ρ b) →
      ScopedControlBranches ρ a → ScopedControlBranches ρ b
    | _, _, _, .nil => .nil
    | _, _, sigma, .cons label sorts next rest =>
      .cons label sorts (next.substitute sigma) (rest.substitute sigma)
end

mutual
  theorem ScopedControl.encode_substitute : ∀ {a b : Nat} (term : ScopedControl ρ a)
      (sigma : Fin a → ScopedControl ρ b),
      (term.substitute sigma).encode = term.encode.substitute (fun index => (sigma index).encode)
    | _, _, .stop, _ => rfl
    | _, _, .jump _, _ => rfl
    | _, _, .transfer _ next, _ => by
      simp only [ScopedControl.substitute, ScopedControl.encode, Term.substitute, Branches.substitute,
        ScopedControl.encode_substitute next]
    | _, _, .choice _ _ _ next rest, _ => by
      simp only [ScopedControl.substitute, ScopedControl.encode, Term.substitute,
        ScopedControl.encode_substitute next, ScopedControlBranches.encode_substitute rest]
    | _, _, .recursion body, _ => by
      simp only [ScopedControl.substitute, ScopedControl.encode, Term.substitute,
        ScopedControl.encode_substitute body, encode_lift]

  theorem ScopedControlBranches.encode_substitute : ∀ {a b : Nat} (rest : ScopedControlBranches ρ a)
      (sigma : Fin a → ScopedControl ρ b),
      (rest.substitute sigma).encode = rest.encode.substitute (fun index => (sigma index).encode)
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [ScopedControlBranches.substitute, ScopedControlBranches.encode, Branches.substitute,
        ScopedControl.encode_substitute next, ScopedControlBranches.encode_substitute rest]
end

def ScopedControl.unfold {depth : Nat} (body : ScopedControl ρ (depth + 1)) : ScopedControl ρ depth :=
  body.substitute (Fin.cases (.recursion body) .jump)

theorem ScopedControl.encode_unfold {depth : Nat} (body : ScopedControl ρ (depth + 1)) :
    body.unfold.encode = body.encode.unfold := by
  unfold ScopedControl.unfold Term.unfold
  rw [ScopedControl.encode_substitute]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> rfl

end Mpst.Scribble
