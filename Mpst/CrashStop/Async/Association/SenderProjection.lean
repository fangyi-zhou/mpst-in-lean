import Mpst.CrashStop.Async.Association.ReceiverProjection

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {c : Scoped.Channel (Fin n)}
  {r : Fin n} {l k : Option Label} {args sorts : List SortName}
  {first h : Runtime n Label SortName 0} {rest : Menu n Label SortName 0}
  {a b : Local n Label SortName}

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts first rest

private theorem index_of_selection {gs : Menu n Label SortName 0}
    (pos : Scoped.Branches.Selects k args h gs) : ∃ i, Scoped.Async.At k args h i gs := by
  induction pos with
  | here => exact ⟨_, .here⟩
  | there _ ih =>
    obtain ⟨_, atPos⟩ := ih
    exact ⟨_, .there atPos⟩

private theorem restore {gs : Choices n Label SortName 0} {v}
    (pos : Scoped.Branches.Selects k args v (dataOnly gs)) :
    k ≠ none ∧ Scoped.Branches.Selects k args v gs := by
  cases gs with
  | nil => cases pos
  | cons label payloads next tail =>
    cases label with
    | none =>
      obtain ⟨data, sel⟩ := restore (gs := tail) pos
      exact ⟨data, .there sel⟩
    | some label =>
      cases pos with
      | here => exact ⟨by simp, .here⟩
      | there later =>
        obtain ⟨data, sel⟩ := restore (gs := tail) later
        exact ⟨data, .there sel⟩

variable [DecidableEq Label] [DecidableEq SortName]

private theorem plain_result {g : Runtime n Label SortName 0}
    (plain : Plain r g) (ok : project r g = some a) :
    ∃ v, visible r g = some v ∧ Scoped.Global.projectRecursive r v = some a ∧ a.distinctLabels := by
  obtain ⟨_, computed⟩ := Option.isSome_iff_exists.mp plain
  obtain ⟨_, seen, projected⟩ := Option.bind_eq_some_iff.mp computed
  rw [plain_eq seen projected] at ok
  split at ok
  · rename_i valid
    cases ok
    exact ⟨_, seen, projected, valid⟩
  · cases ok

private theorem sender_view (plain : Plain c.sender G) (ok : project c.sender G = some a) :
    ∃ m payloads next tail,
      Scoped.Global.projectRecursive c.sender (.branch c m payloads next tail) = some a ∧
      a.distinctLabels ∧ ∀ k args v, Scoped.Branches.Selects k args v (.cons m payloads next tail) →
        k ≠ none ∧ ∃ j h, Scoped.Async.At k args h j (.cons l sorts first rest) ∧
          visible c.sender h = some v := by
  obtain ⟨v, seen, projected, distinct⟩ := plain_result plain ok
  simp only [visible, focus, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at seen
  obtain ⟨_, ⟨_, focused, _, tail, rfl⟩, raw⟩ := seen
  simp only [view, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at raw
  obtain ⟨a', head, as', body, offered⟩ := raw
  cases filtered : dataOnly (.cons l sorts a' as') with
  | nil => rw [filtered] at offered; cases offered
  | cons m payloads next more =>
    rw [filtered] at offered
    cases offered
    refine ⟨_, _, _, _, projected, distinct, ?_⟩
    intro k args v sel
    rw [← filtered] at sel
    obtain ⟨data, original⟩ := restore sel
    obtain ⟨_, middle, eq⟩ :=
      (Scoped.Async.BranchProjection.cons head (view_menu _ body)).symm.selection original
    obtain ⟨_, source, eq'⟩ :=
      (Scoped.Async.BranchProjection.cons focused (focus_menu _ tail)).symm.selection middle
    obtain ⟨_, pos⟩ := index_of_selection source
    exact ⟨data, _, _, pos, by simp [visible, eq', eq]⟩

theorem sender_ready (plain : Plain c.sender G) (ok : project c.sender G = some a) :
    Scoped.Local.Ready a .send c.receiver := by
  obtain ⟨_, _, _, _, computed, _, _⟩ := sender_view plain ok
  obtain ⟨_, out⟩ := Scoped.Global.projectRecursive_output_ready computed
  exact ⟨_, _, _, out⟩

theorem sender_branch (plain : Plain c.sender G) (ok : project c.sender G = some a)
    (out : Scoped.Local.Step .send r k args a b) :
    r = c.receiver ∧ k ≠ none ∧ ∃ j h,
      Scoped.Async.At k args h j (.cons l sorts first rest) ∧ project c.sender h = some b := by
  obtain ⟨_, _, _, _, computed, valid, recover⟩ := sender_view plain ok
  obtain ⟨peer, _, sel, run, distinct⟩ := Scoped.Global.projectRecursive_sender computed valid out
  obtain ⟨data, _, _, pos, seen⟩ := recover _ _ _ sel
  exact ⟨peer, data, _, _, pos, by simpa [distinct] using plain_eq seen run⟩

theorem idle_branch {j} (other : r ≠ c.sender) (idle : r ≠ c.receiver)
    (plain : Plain r G) (ok : project r G = some a)
    (pos : Scoped.Async.At k args h j (.cons l sorts first rest)) :
    project r h = some a := by
  obtain ⟨_, seen, projected, distinct⟩ := plain_result plain ok
  simp only [visible, focus, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at seen
  obtain ⟨_, ⟨_, focused, _, tail, rfl⟩, raw⟩ := seen
  simp only [view, other, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    offer, Option.some.injEq] at raw
  obtain ⟨_, head, _, body, rfl⟩ := raw
  obtain ⟨_, middle, eq⟩ :=
    (Scoped.Async.BranchProjection.cons focused (focus_menu _ tail)).selection (selection pos)
  obtain ⟨v, sel, eq'⟩ := (Scoped.Async.BranchProjection.cons head (view_menu _ body)).selection middle
  have run := Scoped.Global.projectRecursive_idle projected other idle sel
  have vis : visible r h = some v := by unfold visible; rw [eq]; exact eq'
  simpa [distinct] using plain_eq vis run

theorem receiver_keeps_menu (j : Nat) :
    project c.receiver (.branch (.pending c j) l sorts first rest) = project c.receiver G := by
  simp only [project, focus, ↓reduceIte]
  cases focus c.receiver first <;> cases focusRest c.receiver rest <;>
    simp [projectAt, view, c.distinct.symm]

end Mpst.CrashStop.Async.Protocol.Committed
