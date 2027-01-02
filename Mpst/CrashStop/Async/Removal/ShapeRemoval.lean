import Mpst.CrashStop.Async.Removal.Shape

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n d : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {quiet : Bool} {r : Fin n} {gs : Menu n Label SortName d}

private theorem recovery_pos {d : Nat} {gs : Menu n Label SortName d}
    (mem : none ∈ gs.labels) : ∃ j, recoveryIndex gs = some j ∧ gs.labels[j]? = some none := by
  cases gs with
  | nil => cases mem
  | cons l _ _ tail =>
    cases l with
    | none => exact ⟨0, rfl, rfl⟩
    | some k =>
      obtain ⟨j, eq, atJ⟩ := recovery_pos (gs := tail) (by simpa [Scoped.Branches.labels] using mem)
      exact ⟨j+1, by simp [recoveryIndex, eq], atJ⟩

private theorem at_index {k args g j} (pos : Scoped.Async.At k args g j gs) :
    atIndex j gs = some g := by
  induction pos with
  | here => rfl
  | there _ ih => exact ih

private theorem keep_phase {p : Scoped.Async.Phase (Fin n)} {labels : List (Option Label)}
    (ok : PhaseOK R f quiet p labels)
    (ne : match p with | .ready c => r ≠ c.sender | .pending c _ => r ≠ c.receiver) :
    PhaseOK R (mark f r) quiet p labels := by
  cases p with
  | ready c =>
    change r ≠ c.sender at ne
    exact ⟨by simpa [mark, replaceAt, Ne.symm ne] using ok.1, ok.2⟩
  | pending c j =>
    change r ≠ c.receiver at ne
    obtain ⟨live, k, idx, dead, noData⟩ := ok
    refine ⟨by simpa [mark, replaceAt, Ne.symm ne] using live, k, idx, ?_, noData⟩
    intro eq
    simp [mark, replaceAt, dead eq]

private theorem dropped {j k} (ok : MenuShape R f quiet gs) (idx : gs.labels[j]? = some k) :
    ∃ h, atIndex j gs = some h ∧ Shape R f quiet h := by
  obtain ⟨_, _, pos⟩ := label_at idx
  exact ⟨_, at_index pos, (ok.atPos pos).2⟩

mutual
  /-- Every unreliable participant can be removed. The result still has
      coverage and valid pending indices, including under binders. -/
  theorem Shape.remove_role {d : Nat} {quiet : Bool} {g : Runtime n Label SortName d}
      (ok : Shape R f quiet g) (untrusted : ¬ R r) :
      ∃ h, remove f r g = some h ∧ Shape R (mark f r) quiet h := by
    cases g with
    | «end» => exact ⟨.end, rfl, trivial⟩
    | var i => exact ⟨.var i, rfl, trivial⟩
    | mu body =>
      obtain ⟨b, eq, valid⟩ := Shape.remove_role (g := body) (quiet := true) ok untrusted
      refine ⟨collapse (mark f r) (.mu b), by simp [remove, eq], ?_⟩
      unfold collapse
      split
      · exact valid
      · trivial
    | branch p l sorts g gs =>
      obtain ⟨h, first, good⟩ := Shape.remove_role ok.2.2.1 untrusted
      obtain ⟨hs, tail, labels, rest⟩ := MenuShape.remove_role ok.2.2.2 untrusted
      have menu : MenuShape R (mark f r) quiet (.cons l sorts h hs) := ⟨ok.2.1, good, rest⟩
      have phase : PhaseOK R f quiet p (Scoped.Branches.cons l sorts h hs).labels := by
        simpa only [Scoped.Branches.labels, labels] using ok.1
      cases p with
      | ready c =>
        by_cases same : r = c.sender
        · subst r
          obtain ⟨j, eq, idx⟩ := recovery_pos (gs := .cons l sorts h hs) (phase.2.1 untrusted)
          cases live : f c.receiver with
          | true =>
            obtain ⟨u, atU, shape⟩ := dropped menu idx
            exact ⟨u, by simp [remove, first, tail, eq, live, atU], shape⟩
          | false =>
            refine ⟨.branch (.pending c j) l sorts h hs, by simp [remove, first, tail, eq, live],
              ⟨?_, none, idx, ?_, fun _ => rfl⟩, menu⟩
            · simp [mark, replaceAt, c.distinct.symm, live]
            · simp [mark, replaceAt]
        · exact ⟨.branch (.ready c) l sorts h hs, by simp [remove, first, tail, same],
            keep_phase phase same, menu⟩
      | pending c j =>
        by_cases same : r = c.receiver
        · obtain ⟨_, k, idx, _⟩ := phase
          obtain ⟨u, atU, shape⟩ := dropped menu idx
          exact ⟨u, by subst r; simp [remove, first, tail, atU], shape⟩
        · exact ⟨.branch (.pending c j) l sorts h hs, by simp [remove, first, tail, same],
            keep_phase phase same, menu⟩

  theorem MenuShape.remove_role {d : Nat} {quiet : Bool} {gs : Menu n Label SortName d}
      (ok : MenuShape R f quiet gs) (untrusted : ¬ R r) :
      ∃ hs, removeRest f r gs = some hs ∧ hs.labels = gs.labels ∧ MenuShape R (mark f r) quiet hs := by
    cases gs with
    | nil => exact ⟨.nil, rfl, rfl, trivial⟩
    | cons l sorts g gs =>
      obtain ⟨h, a, first⟩ := Shape.remove_role ok.2.1 untrusted
      obtain ⟨hs, b, labels, rest⟩ := MenuShape.remove_role ok.2.2 untrusted
      exact ⟨.cons l sorts h hs, by simp [removeRest, a, b],
        by simp [Scoped.Branches.labels, labels], ok.1, first, rest⟩
end

end Mpst.CrashStop.Async.Protocol.Committed
