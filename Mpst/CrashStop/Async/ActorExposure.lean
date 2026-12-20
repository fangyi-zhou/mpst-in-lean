import Mpst.CrashStop.Async.IdlePreservation

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial At CompatibleHead)
open Scoped (Term Branches)
variable {n : Nat} {Label SortName : Type} {r : Fin n}
  {R : Fin n → Prop} {f : Failed n}

/-- A finite search for the next action. All open branches must expose
    the actor, but a committed prefix only follows its chosen branch. -/
inductive Exposure (r : Fin n) : Runtime n Label SortName 0 → Prop where
  | principal {c : Scoped.Channel (Fin n)} : r = c.sender ∨ r = c.receiver →
      Exposure r (.branch (.ready c) l sorts g gs)
  | hidden {c : Scoped.Channel (Fin n)} : r ≠ c.sender → r ≠ c.receiver →
      (∀ ⦃k args u i⦄, At k args u i (.cons l sorts g gs) → Exposure r u) →
      Exposure r (.branch (.ready c) l sorts g gs)
  | receiver {c : Scoped.Channel (Fin n)} : r = c.receiver →
      Exposure r (.branch (.pending c j) l sorts g gs)
  | selected {c : Scoped.Channel (Fin n)} : r ≠ c.receiver →
      At k args u j (.cons l sorts g gs) → Exposure r u →
      Exposure r (.branch (.pending c j) l sorts g gs)
  | loop : Exposure r body.unfold → Exposure r (.mu body)

private theorem smaller {g : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}
    {k args j} (pos : At k args g j gs) : sizeOf g < sizeOf gs := by
  induction pos with
  | here => simp; omega
  | there _ ih => simp; omega

variable [DecidableEq Label]

private def Lifts (R : Fin n → Prop) (f : Failed n) (r : Fin n) (t : Runtime n Label SortName 0) :=
  ∀ ⦃g : Runtime n Label SortName 0⦄, Shape R f false g → Valid g →
    ∀ ⦃v⦄, visible r g = some v → initial v = t → Exposure r g

private theorem lift_view {t : Runtime n Label SortName 0}
    (nonempty : t ≠ .end)
    (loop : ∀ ⦃body⦄, t = .mu body → Lifts R f r body.unfold)
    (choice : ∀ ⦃c k args a rest⦄, t = .branch (.ready c) k args a rest →
      r ≠ c.sender → r ≠ c.receiver →
      ∀ ⦃m payload u i⦄, At m payload u i (.cons k args a rest) → Lifts R f r u)
    {g : Runtime n Label SortName 0} (shape : Shape R f false g) (valid : Valid g)
    {v} (seen : visible r g = some v) (eq : initial v = t) : Exposure r g := by
  cases g with
  | «end» => cases seen; exact (nonempty eq.symm).elim
  | var i => exact Fin.elim0 i
  | mu body =>
    simp only [visible, focus, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at seen
    obtain ⟨_, ⟨u, fu, rfl⟩, vv⟩ := seen
    have opened := focus_open fu
    cases bindEq : rebind body u with
    | «end» => rw [bindEq] at vv; cases vv; exact (nonempty eq.symm).elim
    | mu b =>
      have same : b = u := by unfold rebind at bindEq; split at bindEq <;> simp_all
      subst b
      rw [bindEq] at vv opened
      simp only [view] at vv
      obtain ⟨w, vw, result⟩ := Option.bind_eq_some_iff.mp vv
      cases result
      apply Exposure.loop
      apply loop (body := initial w) eq.symm shape.opened.relax valid.opened (v := w.unfold)
      · exact Option.bind_eq_some_iff.mpr ⟨_, opened, view_open vw (g := .mu u) (w := .mu w)
          (by simp [view, vw])⟩
      · exact Scoped.Async.initial_unfold w
    | branch | var => unfold rebind at bindEq; split at bindEq <;> contradiction
  | branch p l sorts a gs =>
    cases p with
    | ready c =>
      by_cases src : r = c.sender
      · exact .principal (.inl src)
      by_cases dst : r = c.receiver
      · exact .principal (.inr dst)
      obtain ⟨_, _, _, _, imageEq, image⟩ := ready_image seen
      refine .hidden src dst ?_
      intro k args u i pos
      have s := (MenuShape.atPos (gs := .cons l sorts a gs) shape.2 pos).2
      have ok := (valid_offer.mp valid).2.selected pos
      obtain ⟨w, vw, _⟩ := s.visible ok r
      obtain ⟨_, active⟩ := At.exists_of_alternative ((image _ _ _).mpr
        ⟨fun e => (src e).elim, u, w, pos.alternative_mem, vw, rfl⟩)
      exact choice (eq.symm.trans imageEq) src dst active s ok vw rfl
    | pending c j =>
      by_cases dst : r = c.receiver
      · exact .receiver dst
      obtain ⟨_, idx, _⟩ := shape.1.2
      obtain ⟨_, u, pos⟩ := label_at (gs := .cons l sorts a gs) idx
      rw [visible_pending dst pos] at seen
      have s := (MenuShape.atPos (gs := .cons l sorts a gs) shape.2 pos).2
      exact .selected dst pos (lift_view nonempty loop choice s
        ((valid_offer.mp valid).2.selected pos) seen eq)
termination_by sizeOf g
decreasing_by
  subst_vars
  have lt := smaller pos
  simp at lt ⊢
  omega

private theorem lift_head {t : Runtime n Label SortName 0}
    {rel : Runtime n Label SortName 0 → Local n Label SortName → Prop} {head}
    (covers : CompatibleHead r rel t head) (active : head ≠ .end) : Lifts R f r t := by
  induction covers with
  | absent => exact (active rfl).elim
  | unfold _ ih =>
    intro g s ok v seen eq
    refine lift_view (by simp) ?_ (by simp) s ok seen eq
    intro body same
    cases same
    exact ih active
  | visible action _ =>
    intro g s ok v seen eq
    refine lift_view (by simp) (by simp) ?_ s ok seen eq
    intro c k args a rest same src dst
    cases same
    cases action with
    | readySend sender => exact (src sender).elim
    | readyReceive receiver => exact (dst receiver).elim
  | readyHidden _ _ _ ih =>
    intro g s ok v seen eq
    refine lift_view (by simp) (by simp) ?_ s ok seen eq
    intro c k args a rest same _ _ m payload u i pos
    cases same
    exact ih pos active
  | pendingHidden =>
    intro g s ok v seen eq
    exact lift_view (by simp) (by simp) (by simp) s ok seen eq

theorem Candidate.exposure {g : Runtime n Label SortName 0} {a : Local n Label SortName}
    (candidate : Candidate r g a) (shape : Shape R f false g) (valid : Valid g)
    (active : ¬ Scoped.Local.Exposes a .end) : Exposure r g := by
  obtain ⟨v, seen, ok⟩ := candidate
  obtain ⟨head, obs, _, covers⟩ := ok.heads
  refine lift_head covers ?_ shape valid seen rfl
  intro eq
  subst head
  obtain ⟨u, exposed, view⟩ := obs
  cases u with
  | «end» => exact active exposed
  | branch guard => cases guard; cases view
  | mu | var => cases view

end Mpst.CrashStop.Async.Protocol.Committed
