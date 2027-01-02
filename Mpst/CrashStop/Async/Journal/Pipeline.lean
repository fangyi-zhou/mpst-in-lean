import Mpst.CrashStop.Async.Correspondence.PendingForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {f : Failed n} {R : Fin n → Prop}
  {c d : Scoped.Channel (Fin n)} {r : Fin n} {j : Nat} {l : Option Label} {args : List SortName}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {m : Message Label SortName}

private def menuView (r : Fin n) (gs : Menu n Label SortName 0) :=
  (focusRest r gs).bind (viewRest r)

private theorem menu_cons :
    menuView r (.cons l args g gs) = (do
      let a ← visible r g
      let as ← menuView r gs
      return .cons l args a as) := by
  simp only [menuView, visible, focusRest]
  cases focus r g <;> cases focusRest r gs <;> simp [viewRest]
  all_goals split <;> simp_all

private theorem pending_view :
    visible d.receiver (.branch (.pending d j) l args g gs) =
      (do
        let a ← visible d.receiver g
        let as ← menuView d.receiver gs
        return .branch d l args a as) := by
  simp only [menuView, visible, focus, ↓reduceIte]
  cases focus d.receiver g <;> cases focusRest d.receiver gs <;>
    simp [view, d.distinct.symm, offer]

private theorem ready_view :
    visible c.receiver (.branch (.ready c) l args g gs) =
      visible c.receiver (.branch (.pending c j) l args g gs) := by
  simp only [visible, focus, ↓reduceIte]
  cases focus c.receiver g <;> cases focusRest c.receiver gs <;> simp [view, c.distinct.symm]

private theorem view_project [DecidableEq Label] [DecidableEq SortName]
    (eq : visible r g = visible r h) : project r g = project r h := by
  unfold visible at eq
  unfold project projectAt
  cases a : focus r g <;> cases b : focus r h <;> simp [a, b] at eq ⊢ <;> first | simp [eq] | simp [← eq]

private theorem one_view {e : Action n Label SortName}
    (step : One .selectedOnly R f e j gs hs)
    (keep : ∀ k sorts a b, Scoped.Async.At k sorts a j gs → Move .selectedOnly R f e a b →
      visible r a = visible r b) :
    menuView r gs = menuView r hs := by
  induction j generalizing gs hs with
  | zero =>
    cases step with
    | here move => rw [menu_cons, menu_cons, keep _ _ _ _ .here move]
  | succ i ih =>
    cases step with
    | there move =>
      rw [menu_cons, menu_cons, ih move (fun _ _ _ _ pos => keep _ _ _ _ (.there pos))]

variable [DecidableEq Label] [DecidableEq SortName]

/-- Follow the committed branches to a ready send on c. Pending messages
    may be from different senders. They all target the same receiver. -/
inductive Pipeline (f : Failed n) (c : Scoped.Channel (Fin n)) :
    Runtime n Label SortName 0 → Prop where
  | ready : PlainAway f c.receiver (.branch (.ready c) k sorts a as') →
      Pipeline f c (.branch (.ready c) k sorts a as')
  | pending {p : Scoped.Channel (Fin n)} :
      c.receiver = p.receiver → Marked f p i (.cons k sorts a as') →
      Plain p.receiver (.branch (.pending p i) k sorts a as') →
      (∀ x ys b, Scoped.Async.At x ys b i (.cons k sorts a as') → Pipeline f c b) →
      Pipeline f c (.branch (.pending p i) k sorts a as')

theorem Pipeline.preserves (pipe : Pipeline f c g) (live : f c.receiver = false)
    (move : Move .selectedOnly R f (.send (channel c) m) g h) :
    visible c.receiver g = visible c.receiver h := by
  induction pipe generalizing h with
  | ready =>
    generalize eq : Action.send (channel c) m = e at move
    cases move with
    | send => exact ready_view
    | crash => cases eq
    | loss dead => rw [live] at dead; cases dead
    | ready disjoint => subst e; exact (disjoint rfl).elim
  | pending same _ _ _ ih =>
    generalize eq : Action.send (channel c) m = e at move
    cases move with
    | pending _ bad => cases bad
    | recv | detect | crash => cases eq
    | selected _ _ one =>
      subst e
      rw [same, pending_view, pending_view]
      cases one with
      | here move =>
        rw [← same, ih _ _ _ .here move]
      | there move =>
        rw [← same, one_view move (fun _ _ _ _ pos => ih _ _ _ (.there pos))]

/-- No semantic stability premise. A pending prefix witnesses a live
    receiver via queue alignment, even if the sender has failed. -/
theorem Pipeline.forward (pipe : Pipeline f c g) :
    Forward R f (.send (channel c) m) g := by
  induction pipe with
  | ready plain => exact fun _ _ ok step => sender_forward ok plain step
  | @pending p i k sorts a as' same marked plain children ih =>
    intro s t ok step
    have live : f c.receiver = false := by
      obtain ⟨_, ex, _⟩ := ok
      rw [same]
      exact ex.receiver_live
    refine pending_forward (by intro r eq; cases eq) marked plain ?_ (fun _ => ih) ok step
    intro _ q reduction
    cases reduction with
    | action _ _ move =>
      rw [← same]
      exact Retains.of_eq <| view_project ((Pipeline.pending same marked plain children).preserves live move)

end Mpst.CrashStop.Async.Protocol.Committed
