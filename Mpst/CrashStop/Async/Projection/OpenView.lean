import Mpst.CrashStop.Async.Projection.ViewSubstitution

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial Compatible CompatibleHead)
open Scoped.Async.Association (hasActingParticipant hasActingParticipant_of_participates)
open Scoped (Term liftSubstitution)
variable {n : Nat} {Label SortName : Type} {r : Fin n}
  {body : Runtime n Label SortName 1} {a : Local n Label SortName}
  {R : Fin n → Prop} {f : Failed n} {q : Bool}

/-- Replacing the sole silent return by end can leave vacuous binders.
    Their observed behaviour is still termination. -/
private theorem silent_open {d b : Nat} {u : Runtime n Label SortName d} {i : Fin d}
    {σ : Fin d → Runtime n Label SortName b} {v : Global n Label SortName b}
    (back : returnsTo i u) (stop : σ i = .end)
    (seen : view r (u.substitute σ) = some v) :
    hasActingParticipant r (initial v) = false := by
  cases u with
  | «end» | branch => cases back
  | var j =>
    have eq : i = j := by simpa [returnsTo] using back
    subst j
    simp [Term.substitute, stop, view] at seen
    subst v
    rfl
  | mu u =>
    simp only [Term.substitute, view] at seen
    obtain ⟨w, eq, result⟩ := Option.bind_eq_some_iff.mp seen
    cases result
    exact silent_open (σ := liftSubstitution σ) (u := u) (i := i.succ) back (by simp [liftSubstitution, stop, Term.rename]) eq

private theorem compatible_open {v : Global n Label SortName 1}
    (ok : Scoped.Async.HalfProjects r (initial (.mu v)) a) :
    Scoped.Async.HalfProjects r (initial v.unfold) a := by
  rw [Scoped.Async.initial_unfold]
  obtain ⟨head, obs, unique, covers⟩ := ok.heads
  refine Compatible.of_head obs unique ?_
  simp only [initial] at covers
  cases covers with
  | absent off => exact .absent (fun p => off (.unfold p))
  | unfold next => exact next

variable [DecidableEq Label]

theorem Candidate.opened (ok : Candidate r (.mu body) a)
    (shape : Shape R f q (.mu body)) (valid : Valid (.mu body)) :
    Candidate r body.unfold a := by
  obtain ⟨v, seen, covers⟩ := ok
  obtain ⟨u, eq⟩ : ∃ u, focus r body = some u := by
    cases eq : focus r body with
    | none => simp [visible, focus, eq] at seen
    | some u => exact ⟨_, rfl⟩
  have opened := focus_open eq
  simp [visible, focus, eq] at seen
  cases back : returnsTo 0 u with
  | false =>
    have bindEq : rebind body u = .mu u := by simp [rebind, back]
    rw [bindEq] at opened seen
    simp only [view] at seen
    obtain ⟨w, wEq, result⟩ := Option.bind_eq_some_iff.mp seen
    cases result
    refine ⟨w.unfold, ?_, compatible_open covers⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, opened, view_open wEq (g := .mu u) (w := .mu w)
      (by simp [view, wEq])⟩
  | true =>
    have bindEq : rebind body u = .end := by simp [rebind, back, (valid_mu.mp valid).2]
    rw [bindEq] at opened seen
    simp [view] at seen
    subst v
    obtain ⟨w, visibleEq, _⟩ := shape.opened.visible valid.opened r
    refine ⟨w, visibleEq, ?_⟩
    simp [visible, opened] at visibleEq
    have silent := silent_open (i := 0) (u := u) back (by rfl) visibleEq
    obtain ⟨head, obs, unique, menus⟩ := covers.heads
    have eqHead := menus.inactive (by intro p; cases p)
    subst head
    exact Compatible.of_head obs unique (.absent (fun p => by
      rw [hasActingParticipant_of_participates p] at silent
      cases silent))

variable [DecidableEq SortName]

theorem retains_open (shape : Shape R f q (.mu body)) (valid : Valid (.mu body)) :
    Retains r (.mu body) body.unfold :=
  retains_of_candidates (shape.opened.validView valid.opened r) fun _ ok => ok.opened shape valid

theorem Shape.opens_valid (shape : Shape R f false (.mu body)) (valid : Valid (.mu body)) :
    Opens f body :=
  shape.opens fun _ _ => retains_open shape valid

end Mpst.CrashStop.Async.Protocol.Committed
