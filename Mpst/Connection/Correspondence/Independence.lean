import Mpst.Connection.Core.Semantics

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type} {S : Fin n → Type}

variable {M : System n Label S} {k : Capacity} {a b : Event n Label}
  {s t u : Session Label S}

/-- Include both directions when the event reads the reverse link. -/
def Event.Uses (e : Event n Label) (d : Channel n) : Prop :=
  match e with
  | .connect c _ | .data ⟨.send, c, _⟩ => d = c ∨ d = reverse c
  | .disconnect c | .data ⟨.receive, c, _⟩ => d = c

structure Independent (a b : Event n Label) : Prop where
  actors : ∀ r, ¬ a.Subject r ∨ ¬ b.Subject r
  links : ∀ d, ¬ a.Uses d ∨ ¬ b.Uses d

private theorem untouched {d} (off : ¬ a.Uses d) (q q' : Buffer Label) :
    QueueRule k a d q q' ↔ q' = q := by
  match a with
  | .connect c _ | .disconnect c | .data ⟨.send, c, _⟩ | .data ⟨.receive, c, _⟩ =>
    simp [Event.Uses] at off
    simp [QueueRule, off]

private theorem idle {r} (off : ¬ a.Subject r) (x y : S r) :
    ControlRule M a r x y ↔ y = x := by
  have eq : a.port r = none := Classical.byContradiction off
  simp [ControlRule, eq]

private theorem swap {X : Type} {A B : X → X → Prop} {x y z : X}
    (free : (∀ x y, A x y ↔ y = x) ∨ (∀ x y, B x y ↔ y = x))
    (left : A x y) (right : B y z) : ∃ w, B x w ∧ A w z := by
  rcases free with h | h
  · obtain rfl := (h _ _).mp left
    exact ⟨_, right, (h _ _).mpr rfl⟩
  · obtain rfl := (h _ _).mp right
    exact ⟨_, (h _ _).mpr rfl, left⟩

theorem Independent.commute (ind : Independent a b)
    (left : Step M k a s t) (right : Step M k b t u) :
    ∃ w, Step M k b s w ∧ Step M k a w u := by
  have ctrl (r) := swap ((ind.actors r).imp (idle (M := M)) (idle (M := M)))
    (left.controls r) (right.controls r)
  have fifo (d) := swap ((ind.links d).imp (untouched (k := k)) (untouched (k := k)))
    (left.queues d) (right.queues d)
  exact ⟨⟨fun r => (ctrl r).choose, fun d => (fifo d).choose⟩,
    ⟨fun r => (ctrl r).choose_spec.1, fun d => (fifo d).choose_spec.1⟩,
    ⟨fun r => (ctrl r).choose_spec.2, fun d => (fifo d).choose_spec.2⟩⟩

end Mpst.Connection
