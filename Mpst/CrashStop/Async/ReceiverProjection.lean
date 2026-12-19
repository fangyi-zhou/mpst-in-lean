import Mpst.CrashStop.Async.ReceiverMatch

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {c : Scoped.Channel (Fin n)}
  {s : Config n Label SortName} {j : Nat} {l k : Option Label} {args sorts : List SortName}
  {first : Runtime n Label SortName 0} {rest : Menu n Label SortName 0}

private theorem focus_menu (r : Fin n) {gs hs : Menu n Label SortName 0}
    (ok : focusRest r gs = some hs) :
    Scoped.Async.BranchProjection (fun a b => focus r a = some b) gs hs := by
  cases gs with
  | nil => cases ok; exact .nil
  | cons l sorts next tail =>
    simp only [focusRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, head, _, rest, rfl⟩ := ok
    exact .cons head (focus_menu r rest)

private theorem view_menu (r : Fin n) {gs : Menu n Label SortName 0}
    {hs : Choices n Label SortName 0} (ok : viewRest r gs = some hs) :
    Scoped.Async.BranchProjection (fun a b => view r a = some b) gs hs := by
  cases gs with
  | nil => cases ok; exact .nil
  | cons l sorts next tail =>
    simp only [viewRest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, head, _, rest, rfl⟩ := ok
    exact .cons head (view_menu r rest)

local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts first rest

def visible (r : Fin n) (g : Runtime n Label SortName 0) :=
  (focus r g).bind (view r)

private theorem selection {gs : Menu n Label SortName 0}
    (pos : Scoped.Async.At k args h j gs) : Scoped.Branches.Selects k args h gs := by
  induction pos with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem visible_selection {v}
    (pos : Scoped.Async.At k args h j (.cons l sorts first rest))
    (ok : visible c.receiver P = some v) :
    ∃ a as' b, v = .branch c l sorts a as' ∧
      Scoped.Branches.Selects k args b (.cons l sorts a as') ∧ visible c.receiver h = some b := by
  simp only [visible, focus, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, focused, _, tail, rfl⟩, projected⟩ := ok
  simp only [view, c.distinct.symm, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_eq_some_iff, offer, Option.some.injEq] at projected
  obtain ⟨_, head, _, body, rfl⟩ := projected
  obtain ⟨_, selected, eq⟩ := (Scoped.Async.BranchProjection.cons focused (focus_menu _ tail)).selection (selection pos)
  obtain ⟨_, chosen, eq'⟩ := (Scoped.Async.BranchProjection.cons head (view_menu _ body)).selection selected
  exact ⟨_, _, _, rfl, chosen, by simp [visible, eq, eq']⟩

variable [DecidableEq Label] [DecidableEq SortName]

/-- A check on the blocked receiver alone. All other roles may use full merge. -/
def Plain (r : Fin n) (g : Runtime n Label SortName 0) : Bool :=
  ((visible r g).bind (Scoped.Global.projectRecursive r)).isSome

private theorem plain_eq {r a v}
    (seen : visible r g = some v)
    (plain : Scoped.Global.projectRecursive r v = some a) :
    project r g = if a.distinctLabels then some a else none := by
  obtain ⟨_, focused, viewed⟩ := Option.bind_eq_some_iff.mp seen
  simp [project, focused, projectAt, viewed, plain]

theorem input_of_plain
    (pos : Scoped.Async.At k args h j (.cons l sorts first rest))
    (plain : Plain c.receiver P)
    (success : (project c.receiver P).isSome) :
    InputView c P k args h := by
  obtain ⟨a, computed⟩ := Option.isSome_iff_exists.mp plain
  obtain ⟨_, seen, projected⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨_, _, _, rfl, chosen, branch⟩ := visible_selection pos seen
  have eq := plain_eq seen projected
  rw [eq] at success
  split at success
  · rename_i distinct
    obtain ⟨b, inp, residual, valid⟩ :=
      Scoped.Global.projectRecursive_receiver projected distinct chosen
    exact ⟨a, b, by simpa [distinct] using eq, by simpa [valid] using plain_eq branch residual, inp⟩
  · cases success

/-- Data can still be read after sender failure. Only a pending recovery
    signal requires a failed sender. This is a condition on the annotation. -/
def Marked (f : Failed n) (c : Scoped.Channel (Fin n)) (j : Nat)
    (gs : Menu n Label SortName 0) : Prop :=
  ∀ u, Scoped.Async.At none [] u j gs → f c.sender = true

theorem receiver_correspondence (R : Fin n → Prop)
    (ok : Associated f P s)
    (marked : Marked f c j (.cons l sorts first rest))
    (plain : Plain c.receiver P) :
    ∃ e h t, ReceiverMatch R f c P s e h t ∧ Ordinary e ∧ subject e = c.receiver := by
  obtain ⟨x, ex, _⟩ := id ok
  have success : (project c.receiver P).isSome := by
    have live := ex.receiver_live
    rw [ex.projection _ live]
    cases eq : x.endpoint c.receiver with
    | none => rw [(ex.stopped _).mp eq] at live; cases live
    | some => rfl
  cases ex.aligned with
  | data pos _ _ =>
    obtain ⟨_, matched⟩ := delivery R ok pos (input_of_plain pos plain success)
    exact ⟨_, _, _, matched, ⟨(by intro r eq; cases eq), rfl⟩⟩
  | detect pos _ _ =>
    obtain ⟨_, matched⟩ := detection R ok (marked _ pos) pos (input_of_plain pos plain success)
    exact ⟨_, _, _, matched, ⟨(by intro r eq; cases eq), rfl⟩⟩

end Mpst.CrashStop.Async.Protocol.Committed
