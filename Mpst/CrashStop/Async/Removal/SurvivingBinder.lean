import Mpst.CrashStop.Async.Projection.PruningCompatibility

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial)
open Scoped.Async.Association (hasParticipant)
open Scoped (Term)
variable {n d : Nat} {Label SortName : Type} {r : Fin n}
  {R : Fin n → Prop} {f : Failed n} {q : Bool}
  {g h t : Runtime n Label SortName d}

def Sees (r : Fin n) (g t : Runtime n Label SortName d) :=
  ∃ u v, focus r g = some u ∧ view r u = some v ∧ initial v = t ∧
    ∀ i, returnsTo i t = returnsTo i u

def Survives (r : Fin n) (g h : Runtime n Label SortName d) :=
  ∃ a b, Sees r g a ∧ Sees r h b ∧ Prune r a b

theorem sees_end : Sees r (.end : Runtime n Label SortName d) .end :=
  ⟨.end, .end, rfl, rfl, rfl, fun _ => rfl⟩

private theorem back_spine {d : Nat} {a : Runtime n Label SortName d} {i : Fin d}
    (back : returnsTo i a) : Spine a ∧ ∀ j, returnsTo j a → i = j := by
  cases a with
  | «end» | branch => cases back
  | var k => simp [returnsTo] at back; subst i; simp [Spine, returnsTo]
  | mu body =>
    obtain ⟨spine, only⟩ := back_spine (a := body) (i := i.succ) back
    exact ⟨spine, fun j eq => Fin.succ_inj.mp (only j.succ eq)⟩

private theorem back_closed {body : Runtime n Label SortName (d+1)}
    (back : returnsTo 0 body) : ClosedSpine (.mu body) := by
  obtain ⟨spine, only⟩ := back_spine back
  exact ⟨spine, fun i => Bool.eq_false_iff.mpr fun eq =>
    (Fin.succ_ne_zero i) (only i.succ eq).symm⟩

private theorem same_spine {d : Nat} {a b : Runtime n Label SortName d}
    (cut : Prune r a b) {i} (back : returnsTo i a) : returnsTo i b := by
  cases cut with
  | done | keep | skip => cases back
  | var => exact back
  | loop child => exact same_spine child (i := i.succ) back
  | stop child closed =>
    have bad := same_spine child (i := i.succ) back
    cases (closed.2 i).symm.trans bad

private theorem no_live_spine {d : Nat} {q : Bool} {a : Runtime n Label SortName d}
    (ok : Shape R f q a) (absent : ∀ i, f i = false → hasParticipant i a = false) :
    Spine a := by
  cases a with
  | «end» | var => trivial
  | mu body => exact no_live_spine (a := body) (q := true) ok absent
  | branch p l args g gs =>
    cases p with
    | ready c =>
      have off := absent _ ok.1.1
      obtain ⟨left, _⟩ := Bool.or_eq_false_iff.mp off
      have no := (Bool.or_eq_false_iff.mp left).1
      change decide (c.sender = c.sender ∨ c.sender = c.receiver) = false at no
      simp at no
    | pending c j =>
      have off := absent _ ok.1.1
      cases j <;> have no := (Bool.or_eq_false_iff.mp off).1 <;>
        change decide (c.receiver = c.sender ∨ c.receiver = c.receiver) = false at no <;> simp at no

variable [DecidableEq Label]

private theorem focused_spine {d : Nat} {g : Runtime n Label SortName d}
    (spine : Spine g) (ok : Valid g) : focus r g = some g ∧
      ∀ v, view r g = some v → initial v = g := by
  cases g with
  | «end» | var => exact ⟨rfl, fun _ eq => by cases eq; rfl⟩
  | branch => cases spine
  | mu body =>
    obtain ⟨eq, seen⟩ := focused_spine (g := body) spine (valid_mu.mp ok).1
    refine ⟨by simp [focus, eq], ?_⟩
    intro v vv
    simp only [view] at vv
    obtain ⟨w, vw, result⟩ := Option.bind_eq_some_iff.mp vv
    cases result
    exact congrArg Term.mu (seen w vw)

private theorem sees_loop {a u : Runtime n Label SortName (d+1)}
    (ok : Valid (.mu a)) (seen : Sees r a u) :
    Sees r (.mu a) (if returnsTo 0 u then .end else .mu u) := by
  obtain ⟨w, v, fw, vv, rfl, eq⟩ := seen
  rw [eq]
  cases back : returnsTo 0 w with
  | true =>
    exact ⟨.end, .end, by simp [focus, fw, rebind, back, (valid_mu.mp ok).2],
      rfl, rfl, fun _ => rfl⟩
  | false =>
    exact ⟨.mu w, .mu v, by simp [focus, fw, rebind, back], by simp [view, vv],
      rfl, fun i => eq i.succ⟩

theorem Survives.loop {a b : Runtime n Label SortName (d+1)}
    (pair : Survives r a b) (before : Valid (.mu a)) (after : Valid b)
    (shape : Shape R f true b) : Survives r (.mu a) (collapse f (.mu b)) := by
  obtain ⟨u, v, su, sv, cut⟩ := pair
  unfold collapse
  split
  · rename_i keep
    have guard : returnsTo 0 b = false := by
      apply Bool.eq_false_iff.mpr
      intro back
      have eq := collapse_silent (f := f) back
      simp [collapse, keep] at eq
    refine ⟨_, _, sees_loop before su, sees_loop (valid_mu.mpr ⟨after, guard⟩) sv, ?_⟩
    split
    · rename_i back
      simp only [same_spine cut back, ↓reduceIte]
      exact .done
    · split
      · rename_i back
        exact .stop cut (back_closed back)
      · exact .loop cut
  · rename_i off
    simp at off
    have spine := no_live_spine (R := R) (f := f) shape off.1
    obtain ⟨fw, image⟩ := focused_spine (r := r) spine after
    obtain ⟨w, z, eq, vv, rfl, _⟩ := sv
    cases Option.some.inj (fw.symm.trans eq)
    rw [image z vv] at cut
    refine ⟨_, _, sees_loop before su, sees_end, ?_⟩
    split
    · exact .done
    · exact .stop cut ⟨spine, fun i => (spine.use i.succ).symm.trans (off.2 i)⟩

end Mpst.CrashStop.Async.Protocol.Committed
