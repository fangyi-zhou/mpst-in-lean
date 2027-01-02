import Mpst.CrashStop.Async.Removal.ShapePreservation
import Mpst.Scoped.Async.Association.Initial

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async.Association (hasActingParticipant hasActingParticipant_of_participates)
variable {n d : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}

private theorem plain_inactive {g : Runtime n Label SortName 0} {a : Local n Label SortName}
    {rel : Runtime n Label SortName 0 → Local n Label SortName → Prop}
    (head : Scoped.Async.HeadProjection r rel g a) (absent : ¬ Scoped.Async.Participates r g) :
    a = .end := by
  induction head with
  | absent => rfl
  | unfold _ ih => exact ih (fun p => absent (.unfold p))
  | readySend eq => exact (absent (.ready (.inl eq))).elim
  | readyReceive eq => exact (absent (.ready (.inr eq))).elim
  | readyHidden _ _ _ ih => exact ih .here (fun p => absent (.underReady .here p))
  | pendingReceive eq => exact (absent (.pending eq)).elim
  | pendingHidden _ pos _ ih => exact ih (fun p => absent (.underPending pos p))

open Scoped.Local in
private theorem full_inactive [DecidableEq Label] [DecidableEq SortName]
    {g : Global n Label SortName 0} {a : Local n Label SortName}
    (pr : Scoped.Global.projectFull r g = some a)
    (off : hasActingParticipant r (Scoped.Async.initial g) = false) :
    Exposes a .end := by
  obtain ⟨_, projects, same⟩ := Scoped.Global.projectFull_initial_projects pr
  obtain ⟨_, _, left, right, related⟩ := same.half.sync.heads
  obtain rfl := Async.Tree.observes_functional (projects.heads.1 off) right
  cases related
  obtain ⟨head, exposed, eq⟩ := left
  cases head <;> simp [headView] at eq
  exact exposed

private theorem ready_off {l args} {g : Runtime n Label SortName d} {gs}
    (off : hasActingParticipant r (.branch (.ready c) l args g gs) = false) :
    r ≠ c.sender ∧ r ≠ c.receiver ∧ hasActingParticipant r g = false ∧
      hasActingParticipant r (.branch (.ready c) l args .end gs) = false := by
  obtain ⟨left, tail⟩ := Bool.or_eq_false_iff.mp off
  obtain ⟨both, first⟩ := Bool.or_eq_false_iff.mp left
  change decide (r = c.sender ∨ r = c.receiver) = false at both
  have ne := of_decide_eq_false both
  exact ⟨fun e => ne (.inl e), fun e => ne (.inr e), first,
    Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨both, rfl⟩, tail⟩⟩

mutual
  private def Focused (r : Fin n) : {d : Nat} → Runtime n Label SortName d → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => Focused r body
    | _, .branch (.ready _) _ _ g gs => Focused r g ∧ FocusedMenu r gs
    | _, .branch (.pending p _) _ _ _ _ => r = p.receiver
  private def FocusedMenu (r : Fin n) : {d : Nat} → Menu n Label SortName d → Prop
    | _, .nil => True
    | _, .cons _ _ g gs => Focused r g ∧ FocusedMenu r gs
end

mutual
  private theorem focused {d : Nat} {g h : Runtime n Label SortName d}
      (ok : focus r g = some h) : Focused r h := by
    cases g with
    | «end» | var => cases ok; trivial
    | mu body =>
      simp only [focus, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨b, eq, rfl⟩ := ok
      unfold rebind
      split
      · trivial
      · exact focused (h := b) eq
    | branch p l args a as' =>
      cases p with
      | ready =>
        simp only [focus, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at ok
        obtain ⟨_, eq, _, tail, rfl⟩ := ok
        exact ⟨focused eq, focused_menu tail⟩
      | pending p j =>
        by_cases same : r = p.receiver
        · simp only [focus, same, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at ok
          obtain ⟨_, _, _, _, rfl⟩ := ok
          exact same
        · cases j with
          | zero => simp only [focus, same, ↓reduceIte] at ok; exact focused ok
          | succ => simp only [focus, same, ↓reduceIte] at ok; exact focused_at ok
  private theorem focused_menu {d : Nat} {gs hs : Menu n Label SortName d}
      (ok : focusRest r gs = some hs) : FocusedMenu r hs := by
    cases gs with
    | nil => cases ok; trivial
    | cons =>
      simp only [focusRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_, eq, _, tail, rfl⟩ := ok
      exact ⟨focused eq, focused_menu tail⟩
  private theorem focused_at {d j : Nat} {gs : Menu n Label SortName d} {h}
      (ok : focusAt r j gs = some h) : Focused r h := by
    cases gs with
    | nil => cases ok
    | cons =>
      cases j with
      | zero => simp only [focusAt] at ok; exact focused ok
      | succ => simp only [focusAt] at ok; exact focused_at ok
end

mutual
  private theorem inactive_view {d : Nat} {g : Runtime n Label SortName d} {v}
      (clean : Focused r g) (off : hasActingParticipant r g = false)
      (seen : view r g = some v) : Scoped.Async.initial v = g := by
    cases g with
    | «end» | var => cases seen; rfl
    | mu body =>
      simp only [view, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at seen
      obtain ⟨_, eq, rfl⟩ := seen
      rw [Scoped.Async.initial, inactive_view (g := body) clean off eq]
    | branch p l args a as' =>
      cases p with
      | pending p j =>
        change r = p.receiver at clean
        cases j <;> have ne : decide (r = p.receiver) = false := (Bool.or_eq_false_iff.mp off).1 <;>
          simp [clean] at ne
      | ready p =>
        obtain ⟨ne, _, first, rest⟩ := ready_off off
        simp only [view, ne, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
          offer, Option.some.injEq] at seen
        obtain ⟨_, eq, _, tail, rfl⟩ := seen
        rw [Scoped.Async.initial, inactive_view clean.1 first eq,
          inactive_menu clean.2 rest tail]
  private theorem inactive_menu {c : Scoped.Channel (Fin n)} {d : Nat} {gs : Menu n Label SortName d} {vs l args}
      (clean : FocusedMenu r gs)
      (off : hasActingParticipant r (.branch (.ready c) l args .end gs) = false)
      (seen : viewRest r gs = some vs) : Scoped.Async.initialAlternatives vs = gs := by
    cases gs with
    | nil => cases seen; rfl
    | cons k sorts a rest =>
      obtain ⟨left, tail⟩ := Bool.or_eq_false_iff.mp off
      obtain ⟨first, more⟩ := Bool.or_eq_false_iff.mp tail
      have silent : hasActingParticipant r (.branch (.ready c) l args .end rest) = false :=
        Bool.or_eq_false_iff.mpr ⟨left, more⟩
      simp only [viewRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at seen
      obtain ⟨_, eq, _, next, rfl⟩ := seen
      rw [Scoped.Async.initialAlternatives, inactive_view (g := a) clean.1 first eq,
        inactive_menu clean.2 silent next]
end

theorem active_of_projection [DecidableEq Label] [DecidableEq SortName]
    {g : Runtime n Label SortName 0} {a}
    (pr : project r g = some a) (running : ¬ Scoped.Local.Exposes a .end) : Active r g := by
  obtain ⟨u, eq, success⟩ := Option.bind_eq_some_iff.mp pr
  refine ⟨u, eq, Bool.eq_true_of_ne_false ?_⟩
  intro off
  obtain ⟨v, seen, result⟩ := Option.bind_eq_some_iff.mp success
  have inactive : hasActingParticipant r (Scoped.Async.initial v) = false := by
    rw [inactive_view (focused eq) off seen, off]
  apply running
  split at result
  · rename_i b plain
    split at result
    · cases result
      obtain ⟨_, exposed, head⟩ := (Scoped.Global.projectRecursive_async plain).exposes
      have done := plain_inactive head (by
        intro active
        rw [hasActingParticipant_of_participates active] at inactive
        cases inactive)
      rwa [done] at exposed
    · cases result
  · exact full_inactive result inactive

theorem Shape.crashes [DecidableEq Label] [DecidableEq SortName]
    {R : Fin n → Prop} {f : Failed n} {g : Runtime n Label SortName 0}
    (ok : Shape R f false g)
    (keep : ∀ r h, ¬ R r → f r = false → Active r g → remove f r g = some h →
      ∀ i, f i = false → i ≠ r → Retains i g h) :
    CrashReady R f g :=
  ok.crash_ready (fun _ _ _ _ => active_of_projection) keep

end Mpst.CrashStop.Async.Protocol.Committed
