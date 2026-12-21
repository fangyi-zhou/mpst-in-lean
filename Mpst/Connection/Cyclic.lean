import Mpst.Connection.Fork

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

def expose {α : Type} : Term α → Term α
  | .mu t => t.unfold
  | t => t

theorem route_expose {w} : Route (expose g) w ↔ Route g w := by
  cases g with
  | mu t =>
    refine ⟨Route.unfold, ?_⟩
    intro p; cases p with
    | stop => exact .stop
    | unfold h => exact h
  | _ => rfl

theorem read_expose {t : Local n L 0} {d r} : Reads (expose t) r d ↔ Reads t r d := by
  cases t with
  | mu u =>
    unfold Reads
    generalize d r = ps
    constructor
    · rintro ⟨_, p⟩
      cases p with
      | empty => exact ⟨_, .empty⟩
      | cons h tail => exact ⟨_, .cons (.unfold h) tail⟩
    · rintro ⟨_, p⟩
      cases p with
      | empty => exact ⟨_, .empty⟩
      | cons h tail => cases h; exact ⟨_, .cons (by assumption) tail⟩
  | _ => rfl

theorem expose_matches {d} (ok : Matches (expose g) (fun r => expose (ls r)) d) :
    Matches g ls d := by
  simpa only [Matches, route_expose, read_expose] using ok

abbrev Cut (n : Nat) (L : Type) := Global n L 0 → Family n L → Prop

def mark (seen : Fin n → Bool) (a : Interaction n L) := fun r => seen r || (a.port r).isSome

variable [DecidableEq L]

/-- A finite derivation between recursive calls. The seen set is reset
    at each cut, and tracked independently down each choice arm. -/
inductive Layer (R : Cut n L) : (Fin n → Bool) → Cut n L where
  | done {seen src x} : Fragment src x → Layer R seen src x
  | again {seen src x} : (∀ r, seen r = true) → R src x → Layer R seen src x
  | align {seen src x y} :
      (∀ r, expose (x r) = expose (y r)) → Layer R seen src y → Layer R seen src x
  | openHead {seen src x} :
      Layer R seen (expose src) (fun r => expose (x r)) → Layer R seen src x
  | prefix {seen src x} (a : Interaction n L) :
      Layer R (mark seen a) src x → Layer R seen (single a src) (prepend a x)
  | fork {seen} {a b : Interaction n L} {u v} {x y z : Family n L} (s : Fin n) :
      Layer R seen (single a u) x → Layer R seen (single b v) y →
      (∀ r, join? (x r) (y r) = some (z r)) →
      (∀ r, informed s x y r ∧ informed s y x r) →
      Layer R seen (binary a u b v) z

variable {R : Cut n L}

def Within (m : Nat) (seen : Fin n → Bool) (d : Demand n L) :=
  ∀ r, (d r).length ≤ if seen r then m else m+1

omit [DecidableEq L] in
theorem Within.next {m seen} {d : Demand n L} (h : Within m seen d) (a : Interaction n L) :
    Within m (mark seen a) (rest a d) := by
  intro r
  have bound := h r
  cases p : seen r <;> cases q : a.port r <;>
    simp [mark, rest, p, q] at bound ⊢ <;> omega

theorem Layer.sound {m seen} (layer : Layer R seen g ls)
    (back : ∀ {src x}, R src x → ∀ d, Consistent d → (∀ r, (d r).length ≤ m) → Matches src x d)
    {d} (co : Consistent d) (size : Within m seen d) : Matches g ls d := by
  induction layer generalizing d with
  | done h => exact h.exactness _ co
  | again allSeen h => exact back h d co (fun r => by simpa [allSeen r] using size r)
  | align eq _ ih =>
    have same (r : Fin n) := congrArg (fun t => Reads t r d) (eq r)
    simp only [read_expose] at same
    simpa only [Matches, same] using ih co size
  | openHead _ ih => exact expose_matches (ih co size)
  | «prefix» a _ ih =>
    exact prefix_matches (fun ok => ih (co.rest ok) (size.next a))
  | fork _ _ _ joined tags left right =>
    exact fork_matches co (left co size) (right co size) joined tags

def Closed (R : Cut n L) := ∀ ⦃src x⦄, R src x → Layer R (fun _ => false) src x

theorem Closed.exactness (closed : Closed R) (root : R g ls) : Exact g ls := by
  suffices ∀ m : Nat, ∀ {src x}, R src x → ∀ d, Consistent d →
      (∀ r, (d r).length ≤ m) → Matches src x d by
    intro d co
    obtain ⟨m, bound⟩ := common_bound (fun r => (d r).length)
    exact this m root d co bound
  intro m
  induction m with
  | zero =>
    intro src x _ d _ small
    have nil : Fits d [] := fun r => by simpa [view] using small r
    exact ⟨fun _ => blank nil x, fun _ => ⟨[], .stop, nil⟩⟩
  | succ m ih =>
    intro src x h d co size
    exact (closed h).sound ih co size

theorem Closed.correspondence (closed : Closed R) (root : R g ls)
    (compiled : compile g = some (endpoints ls)) (bound : Capacity) :
    Forward g ls bound ∧ Backward g ls bound :=
  (closed.exactness root).correspondence compiled bound

end Mpst.Connection.Choreography
