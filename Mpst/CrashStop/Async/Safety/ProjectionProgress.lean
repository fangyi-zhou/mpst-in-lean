import Mpst.CrashStop.Async.Safety.ProjectionSafety

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]
  {R : Fin n → Prop} {f : Failed n} {g : Runtime n Label SortName 0}
  {s : Config n Label SortName} {r : Fin n}

private theorem no_branch {p l args u us}
    (shape : Shape R f false (.branch p l args u us))
    (ok : Associated f (.branch p l args u us) s)
    (stuck : ∀ e, ¬ Enabled R s e) : False := by
  obtain ⟨e, t, _, _, step⟩ := branch_enabled ok shape
  exact stuck e ⟨t, step⟩

theorem Exposure.progress (seen : Exposure r g) (shape : Shape R f false g)
    (valid : Valid g) (ok : Associated f g s) (stuck : ∀ e, ¬ Enabled R s e) : False := by
  induction seen with
  | loop _ ih => exact ih shape.opened.relax valid.opened (ok.unfold (shape.opens_valid valid))
  | _ => exact no_branch shape ok stuck

theorem Realized.quiescent (realized : Realized R s)
    (stuck : ∀ e, ¬ Enabled R s e) :
    Available s ∧ (∀ i a, s.endpoint i = some a → Scoped.Local.Exposes a .end) ∧
      ∀ c, s.queue c = none ∨ s.queue c = some [] := by
  obtain ⟨f, g, shape, valid, ok⟩ := realized
  refine ⟨ok.available, ?_, ?_⟩
  · intro i a live
    cases status : f i with
    | true => rw [(ok.stopped i).mpr status] at live; cases live
    | false =>
      obtain ⟨_, b, on, pr, sub⟩ := ok.implements status
      have done : Scoped.Local.Exposes b .end := by
        apply Classical.byContradiction
        intro running
        exact ((candidate_of_project pr).exposure shape valid running).progress shape valid ok stuck
      cases Option.some.inj (live.symm.trans on)
      exact sub.ended done
  · intro c
    cases status : f c.receiver with
    | true => exact .inl ((ok.available c).mpr ((ok.stopped _).mpr status))
    | false =>
      right
      cases ok.queues with
      | done empty | loop empty => exact empty c status
      | _ => exact (no_branch shape ok stuck).elim

theorem Realized.complete (realized : Realized R s) (normal : CanonicalEnds s)
    (stuck : ∀ e, ¬ Enabled R s e) : Complete s := by
  obtain ⟨available, ends, queues⟩ := realized.quiescent stuck
  refine ⟨available, ?_, queues⟩
  intro i
  cases on : s.endpoint i with
  | none => exact .inl rfl
  | some a => exact .inr (congrArg some (normal on (ends i a on)))

theorem Realized.deadlockFree (ok : Realized R s) (normal : Always R CanonicalEnds s) :
    DeadlockFree R s :=
  ⟨ok.safe, fun run => (realized_safety.after_run ok run).complete (normal run)⟩

end Mpst.CrashStop.Async.Protocol.Committed
