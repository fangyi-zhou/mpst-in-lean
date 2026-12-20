import Mpst.CrashStop.Async.ShapeRemoval
import Mpst.CrashStop.Async.CrashForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {e : Action n Label SortName} {g h : Runtime n Label SortName 0}

theorem Shape.child {p l sorts k args j} {gs : Menu n Label SortName 0}
    (shape : Shape R f false (.branch p l sorts g gs))
    (pos : Scoped.Async.At k args h j (.cons l sorts g gs)) : Shape R f false h :=
  (MenuShape.atPos (gs := .cons l sorts g gs) shape.2 pos).2

theorem Shape.move (move : Move .selectedOnly R f e g h)
    (ok : Shape R f false g) (ordinary : Ordinary e) : Shape R f false h := by
  induction move using Move.rec
      (motive_2 := fun e gs hs _ => MenuShape R f false gs → Ordinary e →
        hs.labels = gs.labels ∧ MenuShape R f false hs)
      (motive_3 := fun e _ gs hs _ => MenuShape R f false gs → Ordinary e →
        hs.labels = gs.labels ∧ MenuShape R f false hs) with
  | send live pos => exact ⟨⟨live, _, at_label pos, by simp, by simp⟩, ok.2⟩
  | loss _ pos | recv pos | detect _ pos =>
    exact ok.child pos
  | crash => exact (ordinary _ rfl).elim
  | unfold _ ih => exact ih ok.opened.relax ordinary
  | ready _ _ _ ih | selected _ _ _ ih =>
    obtain ⟨eq, children⟩ := ih ok.2 ordinary
    refine ⟨?_, children⟩
    simp only [Scoped.Branches.labels] at eq
    rw [eq]
    exact ok.1
  | pending _ bad => cases bad
  | nil => exact ⟨rfl, trivial⟩
  | cons _ _ first rest =>
    rename_i valid ord
    obtain ⟨eq, tail⟩ := rest valid.2.2 ord
    exact ⟨by simp [Scoped.Branches.labels, eq], valid.1, first valid.2.1 ord, tail⟩
  | here _ ih =>
    rename_i valid ord
    exact ⟨rfl, valid.1, ih valid.2.1 ord, valid.2.2⟩
  | there _ ih =>
    rename_i valid ord
    obtain ⟨eq, tail⟩ := ih valid.2.2 ord
    exact ⟨by simp [Scoped.Branches.labels, eq], valid.1, valid.2.1, tail⟩

theorem Shape.step (ok : Shape R f false g) (move : Reduces R f e g h) :
    Shape R (after f e) false h := by
  cases move with
  | action ordinary _ act =>
    have same : after f e = f := by
      cases e with
      | crash => exact (ordinary _ rfl).elim
      | _ => rfl
    rw [same]
    exact ok.move act ordinary
  | failure untrusted _ _ cut =>
    obtain ⟨_, eq, valid⟩ := ok.remove_role untrusted
    cases Option.some.inj (eq.symm.trans cut)
    exact valid

theorem Shape.run {trace} {f' : Failed n} (ok : Shape R f false g)
    (path : Run (transition R) trace (f, g) (f', h)) : Shape R f' false h := by
  induction trace generalizing f g with
  | nil => cases path; exact ok
  | cons e rest ih =>
    cases path with
    | @cons _ _ mid _ _ step suffix =>
      obtain ⟨j, u⟩ := mid
      obtain ⟨move, status⟩ := step
      apply ih _ suffix
      change j = after f e at status
      rw [status]
      exact ok.step move

theorem reachable_shape {reliable : Fin n → Bool} {a : Global n Label SortName 0} {trace}
    (ok : covered reliable a)
    (path : Run (transition (fun i => reliable i)) trace
      (fun _ => false, Scoped.Async.initial a) (f, h)) :
    Shape (fun i => reliable i) f false h :=
  (initial_shape ok).run path

theorem Shape.marked {c : Scoped.Channel (Fin n)} {j l sorts gs}
    (ok : Shape R f false (.branch (.pending c j) l sorts g gs)) :
    Marked f c j (.cons l sorts g gs) := by
  intro u pos
  obtain ⟨_, k, idx, dead, _⟩ := ok.1
  exact dead (Option.some.inj (idx.symm.trans (at_label pos)))

variable [DecidableEq Label] [DecidableEq SortName]

theorem Shape.opens {body : Runtime n Label SortName 1}
    (ok : Shape R f false (.mu body))
    (projects : ∀ i, f i = false → Retains i (.mu body) body.unfold) :
    Opens f body :=
  ⟨projects, fun _ empty => ok.opened.empty_queues empty⟩

theorem Shape.crash_ready (ok : Shape R f false g)
    (active : ∀ r, ¬ R r → f r = false → ∀ a, project r g = some a →
      ¬ Scoped.Local.Exposes a .end → Active r g)
    (keep : ∀ r h, ¬ R r → f r = false → Active r g → remove f r g = some h →
      ∀ i, f i = false → i ≠ r → Retains i g h) :
    CrashReady R f g := by
  intro r bad live a pr running
  have on := active r bad live a pr running
  obtain ⟨h, eq, _⟩ := ok.remove_role bad
  exact ⟨on, h, eq, keep r h bad live on eq⟩

end Mpst.CrashStop.Async.Protocol.Committed
