import Mpst.CrashStop.Async.Selected

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n d : Nat} {Label SortName : Type} {f : Failed n} {r : Fin n}
  {q : Buffers n Label SortName} {g h : Runtime n Label SortName 0}
  {gs hs : Menu n Label SortName 0} {j : Nat} {l : Option Label} {args : List SortName}

mutual
  /-- A detection signal never carries a payload, even in discarded branches. -/
  def Tagged : {d : Nat} → Runtime n Label SortName d → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => Tagged body
    | _, .branch _ k sorts a rest => (k = none → sorts = []) ∧ Tagged a ∧ TaggedMenu rest
  def TaggedMenu : {d : Nat} → Menu n Label SortName d → Prop
    | _, .nil => True
    | _, .cons k sorts a rest => (k = none → sorts = []) ∧ Tagged a ∧ TaggedMenu rest
end

mutual
  theorem tagged_initial {d : Nat} {reliable : Fin n → Bool} {a : Global n Label SortName d}
      (ok : covered reliable a) : Tagged (Scoped.Async.initial a) := by
    cases a with
    | «end» | var => trivial
    | mu body => exact tagged_initial (a := body) ok
    | branch =>
      simp only [covered, Bool.and_eq_true, Bool.or_eq_true] at ok
      refine ⟨?_, tagged_initial ok.1.2, tagged_initial_menu ok.2⟩
      intro eq
      simpa [eq] using ok.1.1.2
  theorem tagged_initial_menu {d : Nat} {reliable : Fin n → Bool} {as' : Choices n Label SortName d}
      (ok : coveredRest reliable as') : TaggedMenu (Scoped.Async.initialAlternatives as') := by
    cases as' with
    | nil => trivial
    | cons =>
      simp only [coveredRest, Bool.and_eq_true, Bool.or_eq_true] at ok
      refine ⟨?_, tagged_initial ok.1.2, tagged_initial_menu ok.2⟩
      intro eq
      simpa [eq] using ok.1.1
end

private theorem removed_index (pos : Scoped.Async.At l args g j gs)
    (ok : TaggedMenu gs) (removed : removeRest f r gs = some hs) :
    Tagged g ∧ ∃ u, remove f r g = some u ∧ Scoped.Async.At l args u j hs ∧ atIndex j hs = some u := by
  induction pos generalizing hs with
  | here =>
    simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at removed
    obtain ⟨_, a, _, _, rfl⟩ := removed
    exact ⟨ok.2.1, _, a, .here, rfl⟩
  | there _ ih =>
    simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at removed
    obtain ⟨_, _, _, b, rfl⟩ := removed
    obtain ⟨valid, _, a, i, eq⟩ := ih ok.2.2 b
    exact ⟨valid, _, a, .there i, eq⟩

private theorem recovery {j : Nat} {gs hs : Menu n Label SortName 0}
    (ok : TaggedMenu gs) (removed : removeRest f r gs = some hs) (idx : recoveryIndex hs = some j) :
    ∃ u, Scoped.Async.At none [] u j hs ∧ atIndex j hs = some u := by
  cases gs with
  | nil => cases removed; cases idx
  | cons k sorts a rest =>
    simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at removed
    obtain ⟨_, _, _, tail, rfl⟩ := removed
    cases k with
    | none =>
      have eq := ok.1 rfl
      subst sorts
      cases idx
      exact ⟨_, .here, rfl⟩
    | some =>
      simp only [recoveryIndex, Option.map_eq_some_iff] at idx
      obtain ⟨i, pos, rfl⟩ := idx
      obtain ⟨_, sel, eq⟩ := recovery (gs := rest) ok.2.2 tail pos
      exact ⟨_, .there sel, eq⟩
termination_by gs

def close (q : Buffers n Label SortName) (r : Fin n) : Buffers n Label SortName :=
  fun d => if d.receiver = r then none else q d

private theorem close_empty (empty : EmptyLive f q) : EmptyLive (mark f r) (close q r) := by
  intro d live
  simp [mark, replaceAt] at live
  simp [close, live.1, empty d live.2]

private theorem close_pop {c : Scoped.Channel (Fin n)} (rest : List (Message Label SortName)) :
    close (replaceAt q (channel c) (some rest)) r =
      if r = c.receiver then close q r else replaceAt (close q r) (channel c) (some rest) := by
  split <;> funext d <;> by_cases eq : d = channel c
  all_goals first | subst d; simp_all [channel, close, replaceAt] <;> grind | simp [close, replaceAt, eq]

/-- Closing all incoming queues of the failed participant preserves
    alignment with the surviving protocol. Outgoing data remains buffered. -/
theorem remove_queues {f : Failed n} {q : Buffers n Label SortName} {g h}
    (aligned : SelectedQueues f q g) (tags : Tagged g) (removed : remove f r g = some h) :
    SelectedQueues (mark f r) (close q r) h := by
  induction aligned using SelectedQueues.rec (motive_2 := fun q gs _ =>
    ∀ {hs}, TaggedMenu gs → removeRest f r gs = some hs → SelectedAll (mark f r) (close q r) hs)
    generalizing h with
  | done empty => cases removed; exact .done (close_empty empty)
  | loop empty =>
    simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at removed
    obtain ⟨_, _, rfl⟩ := removed
    unfold collapse
    split
    · exact .loop (close_empty empty)
    · exact .done (close_empty empty)
  | @ready _ l sorts a rest c empty _ ih =>
    simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def] at removed
    obtain ⟨b, first, bs, tail, outcome⟩ := removed
    have menu : removeRest f r (.cons l sorts a rest) = some (.cons l sorts b bs) := by
      simp [removeRest, first, tail]
    have all := ih tags menu
    by_cases eq : r = c.sender
    · simp only [eq, ↓reduceIte, Option.bind_eq_some_iff] at outcome
      obtain ⟨i, idx, restEq⟩ := outcome
      obtain ⟨u, pos, atU⟩ := recovery (gs := .cons l sorts a rest) tags menu idx
      cases status : f c.receiver with
      | true =>
        simp [status, atU] at restEq
        subst h
        exact all.atIndex pos
      | false =>
        simp [status] at restEq
        subst h
        exact .detect pos (by simpa [close, channel, eq, c.distinct.symm] using empty status) (all.atIndex pos)
    · simp [eq] at outcome
      subst h
      refine .ready ?_ all
      intro live
      simp [mark, replaceAt] at live
      simpa [close, channel, live.1] using empty live.2
  | @detect _ _ l sorts _ _ _ c pos empty _ ih =>
    simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at removed
    obtain ⟨b, first, bs, tail, outcome⟩ := removed
    obtain ⟨valid, u, cut, index, atU⟩ := removed_index pos tags
      (hs := .cons l sorts b bs) (f := f) (r := r) (by simp [removeRest, first, tail])
    have preserved := ih valid cut
    split at outcome
    · rw [atU] at outcome; cases outcome; exact preserved
    · rename_i ne
      cases outcome
      exact .detect index (by simpa [close, channel, Ne.symm ne] using empty) preserved
  | @data _ _ _ _ l sorts _ _ _ rest c pos head _ ih =>
    simp only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at removed
    obtain ⟨b, first, bs, tail, outcome⟩ := removed
    obtain ⟨valid, u, cut, index, atU⟩ := removed_index pos tags
      (hs := .cons l sorts b bs) (f := f) (r := r) (by simp [removeRest, first, tail])
    have preserved := ih valid cut
    rw [close_pop] at preserved
    split at outcome
    · rename_i eq
      rw [atU] at outcome; cases outcome
      simpa [eq] using preserved
    · rename_i ne
      cases outcome
      exact .data (rest := rest) index (by simpa [close, channel, Ne.symm ne] using head) (by simpa [ne] using preserved)
  | nil => rename_i hs _ removed; cases removed; exact .nil
  | cons _ _ ihHead ihTail =>
    rename_i hs tags removed
    simp only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at removed
    obtain ⟨_, first, _, tail, rfl⟩ := removed
    exact .cons (ihHead tags.2.1 first) (ihTail tags.2.2 tail)

end Mpst.CrashStop.Async.Protocol.Committed
