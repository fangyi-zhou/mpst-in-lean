import Mpst.Scribble.Semantics.Surface
import Mpst.Scoped.Async.Semantics

namespace Mpst.Scribble.Surface.Async

open Scoped

variable {ρ : Type} {depth target : Nat}

abbrev Event (ρ : Type) := Scoped.Async.Event ρ String String

inductive Guard (ρ : Type) where
  | ready (a : ActionOf ρ)
  | pending (a : ActionOf ρ)
  | choice (chooser : ρ)

abbrev State (ρ : Type) := Term (Guard ρ) Unit Empty

def ready (a : ActionOf ρ) (s : State ρ depth) : State ρ depth :=
  .branch (.ready a) () [] s .nil

def pending (a : ActionOf ρ) (s : State ρ depth) : State ρ depth :=
  .branch (.pending a) () [] s .nil

def choice (p : ρ) (s r : State ρ depth) : State ρ depth :=
  .branch (.choice p) () [] s (.cons () [] r .nil)

/-- Commit only on the chooser's send. Passing a pending transfer blocks
its receiver alone, so the sender can run ahead. -/
inductive Step : Event ρ → State ρ depth → State ρ depth → Prop where
  | send : Step ⟨.send, a⟩ (ready a s) (pending a s)
  | receive : Step ⟨.receive, a⟩ (pending a s) s
  | pass {e : Event ρ} {a : ActionOf ρ} :
      e.subject ≠ a.sender → e.subject ≠ a.receiver → Step e s t → Step e (ready a s) (ready a t)
  | wait {e : Event ρ} {a : ActionOf ρ} :
      e.subject ≠ a.receiver → Step e s t → Step e (pending a s) (pending a t)
  | left {a : ActionOf ρ} : a.sender = p → Step ⟨.send, a⟩ s t → Step ⟨.send, a⟩ (choice p s r) t
  | right {a : ActionOf ρ} : a.sender = p → Step ⟨.send, a⟩ r t → Step ⟨.send, a⟩ (choice p s r) t
  | both {e : Event ρ} : e.subject ≠ p → Step e s t → Step e r u →
      Step e (choice p s r) (choice p t u)
  | unfold : Step e body.unfold t → Step e (.mu body) t

private def embed : Surface.Node ρ → Guard ρ
  | .send a => .ready a
  | .choice p => .choice p

mutual
  def initial : {depth : Nat} → SourceOf ρ depth → State ρ depth
    | _, .end => .end
    | _, .var i => .var i
    | _, .mu b => .mu (initial b)
    | _, .branch g l ps s xs => .branch (embed g) l ps (initial s) (initialAlternatives xs)

  def initialAlternatives : {depth : Nat} → Branches (Surface.Node ρ) Unit Empty depth → Branches (Guard ρ) Unit Empty depth
    | _, .nil => .nil
    | _, .cons l ps s xs => .cons l ps (initial s) (initialAlternatives xs)
end

def Traces (s : SourceOf ρ 0) (events : List (Event ρ)) : Prop :=
  ∃ after, Run Step events (initial s) after

mutual
  theorem initial_rename : ∀ {depth target : Nat} (term : SourceOf ρ depth)
      (rho : Fin depth → Fin target), initial (term.rename rho) = (initial term).rename rho
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, rho => by simp only [Term.rename, initial, initial_rename body]
    | _, _, .branch _ _ _ next rest, _ => by
      simp only [Term.rename, initial, initial_rename next, initialAlternatives_rename rest]

  theorem initialAlternatives_rename : ∀ {depth target : Nat}
      (rest : Branches (Surface.Node ρ) Unit Empty depth) (rho : Fin depth → Fin target),
      initialAlternatives (rest.rename rho) = (initialAlternatives rest).rename rho
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [Branches.rename, initialAlternatives, initial_rename next, initialAlternatives_rename rest]
end

private theorem initial_liftSubstitution (sigma : Fin depth → SourceOf ρ target) :
    (fun index => initial (liftSubstitution sigma index)) =
      liftSubstitution (fun index => initial (sigma index)) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · rfl
  · simp [initial_rename]

mutual
  theorem initial_substitute : ∀ {depth target : Nat} (term : SourceOf ρ depth)
      (sigma : Fin depth → SourceOf ρ target),
      initial (term.substitute sigma) = (initial term).substitute (fun i => initial (sigma i))
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, _ => by
      simp only [Term.substitute, initial, initial_substitute body, initial_liftSubstitution]
    | _, _, .branch _ _ _ next rest, _ => by
      simp only [Term.substitute, initial, initial_substitute next, initialAlternatives_substitute rest]

  theorem initialAlternatives_substitute : ∀ {depth target : Nat}
      (rest : Branches (Surface.Node ρ) Unit Empty depth)
      (sigma : Fin depth → SourceOf ρ target),
      initialAlternatives (rest.substitute sigma) =
        (initialAlternatives rest).substitute (fun i => initial (sigma i))
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [Branches.substitute, initialAlternatives, initial_substitute next,
        initialAlternatives_substitute rest]
end

theorem initial_unfold (body : SourceOf ρ (depth + 1)) :
    initial body.unfold = (initial body).unfold := by
  unfold Term.unfold
  rw [initial_substitute]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> rfl

end Mpst.Scribble.Surface.Async
