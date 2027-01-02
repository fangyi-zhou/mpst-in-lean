import Mpst.CrashStop.Async.Core.Selected

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n d : Nat} {Label SortName : Type}

/-- Does the leading sequence of binders return to this free variable
    without crossing a communication? -/
def returnsTo : {d : Nat} → Fin d → Runtime n Label SortName d → Bool
  | _, i, .var j => i == j
  | _, i, .mu body => returnsTo i.succ body
  | _, _, _ => false

/-- Erasing committed prefixes can remove the last guard on a back edge.
    Collapse precisely a newly silent cycle. An unchanged source binder,
    including an ill-guarded one, is left to the ordinary source checker. -/
def rebind (before after : Runtime n Label SortName (d+1)) : Runtime n Label SortName d :=
  if returnsTo 0 after && !returnsTo 0 before then .end else .mu after

@[simp] theorem rebind_same (body : Runtime n Label SortName (d+1)) :
    rebind body body = .mu body := by simp [rebind]

/- A ready choice is still open. After selection only the receiver needs
   its menu. Every other role follows the selected continuation, including
   through other pending prefixes and under recursion binders. -/
mutual
  def focus (r : Fin n) : {depth : Nat} →
      Runtime n Label SortName depth → Option (Runtime n Label SortName depth)
    | _, .end => some .end
    | _, .var i => some (.var i)
    | _, .mu body => return rebind body (← focus r body)
    | _, .branch (.ready c) l sorts g gs =>
      return .branch (.ready c) l sorts (← focus r g) (← focusRest r gs)
    | _, .branch (.pending c j) l sorts g gs =>
      if r = c.receiver then
        return .branch (.pending c j) l sorts (← focus r g) (← focusRest r gs)
      else
        match j with
        | 0 => focus r g
        | i+1 => focusAt r i gs

  def focusRest (r : Fin n) : {depth : Nat} →
      Menu n Label SortName depth → Option (Menu n Label SortName depth)
    | _, .nil => some .nil
    | _, .cons l sorts g gs => return .cons l sorts (← focus r g) (← focusRest r gs)

  def focusAt (r : Fin n) : {depth : Nat} → Nat →
      Menu n Label SortName depth → Option (Runtime n Label SortName depth)
    | _, _, .nil => none
    | _, 0, .cons _ _ g _ => focus r g
    | _, i+1, .cons _ _ _ gs => focusAt r i gs
end

mutual
  theorem focus_initial (r : Fin n) : ∀ {d : Nat} (g : Global n Label SortName d),
      focus r (Scoped.Async.initial g) = some (Scoped.Async.initial g)
    | _, .end | _, .var _ => rfl
    | _, .mu body => by simp [Scoped.Async.initial, focus, focus_initial r body]
    | _, .branch c l sorts next gs => by
      simp [Scoped.Async.initial, focus, focus_initial r next, focus_initialRest r gs]

  theorem focus_initialRest (r : Fin n) : ∀ {d : Nat} (gs : Choices n Label SortName d),
      focusRest r (Scoped.Async.initialAlternatives gs) = some (Scoped.Async.initialAlternatives gs)
    | _, .nil => rfl
    | _, .cons l sorts g rest => by
      simp [Scoped.Async.initialAlternatives, focusRest, focus_initial r g, focus_initialRest r rest]
end

open Scoped.Async (At)

theorem at_of_index {hs : Menu n Label SortName d} {j b}
    (eq : atIndex j hs = some b) : ∃ k args, At k args b j hs := by
  induction j generalizing hs with
  | zero =>
    cases hs with
    | nil => cases eq
    | cons => cases eq; exact ⟨_, _, .here⟩
  | succ j ih =>
    cases hs with
    | nil => cases eq
    | cons _ _ _ rest =>
      obtain ⟨_, _, pos⟩ := ih (hs := rest) eq
      exact ⟨_, _, .there pos⟩

theorem branch_lt_menu {g : Runtime n Label SortName d} {gs : Menu n Label SortName d}
    {k args j} (pos : At k args g j gs) : sizeOf g < sizeOf gs := by
  induction pos with
  | here => simp; omega
  | there _ ih => simp; omega

theorem aligned_at {gs hs : Menu n Label SortName d}
    {rel : Runtime n Label SortName d → Runtime n Label SortName d → Prop}
    {k args g j} (ok : Scoped.Async.BranchProjection rel gs hs) (pos : At k args g j gs) :
    ∃ h, At k args h j hs ∧ rel g h := by
  induction pos generalizing hs with
  | here => cases ok with | cons head _ => exact ⟨_, .here, head⟩
  | there _ ih =>
    cases ok with
    | cons _ rest =>
      obtain ⟨_, p, step⟩ := ih rest
      exact ⟨_, .there p, step⟩

theorem focusAt_eq {r : Fin n} {m args j} {next : Runtime n Label SortName d} {gs}
    (atPos : Scoped.Async.At m args next j gs) : focusAt r j gs = focus r next := by
  induction atPos with
  | here => rfl
  | there _ ih => exact ih

variable [DecidableEq Label] [DecidableEq SortName]

def project (r : Fin n) (g : Runtime n Label SortName 0) :=
  (focus r g).bind (projectAt r)

theorem initial_eq (r : Fin n) (g : Global n Label SortName 0) :
    project r (Scoped.Async.initial g) = projectAt r (Scoped.Async.initial g) := by
  simp [project, focus_initial]

theorem pending_eq {r : Fin n} {c : Scoped.Channel (Fin n)} {m args j l sorts g gs}
    {next : Runtime n Label SortName 0} (other : r ≠ c.receiver)
    (atPos : Scoped.Async.At m args next j (.cons l sorts g gs)) :
    project r (.branch (.pending c j) l sorts g gs) = project r next := by
  cases atPos with
  | here => simp [project, focus, other]
  | there pos => simp [project, focus, other, focusAt_eq pos]

structure Exact (f : Failed n) (g : Runtime n Label SortName 0) (x : Config n Label SortName) : Prop where
  stopped : ∀ r, x.endpoint r = none ↔ f r = true
  projection : ∀ r, f r = false → project r g = x.endpoint r
  available : Available x
  aligned : SelectedQueues f x.queue g

def Associated (f : Failed n) (g : Runtime n Label SortName 0) (s : Config n Label SortName) :=
  ∃ x, Exact f g x ∧ Refines s x

end Mpst.CrashStop.Async.Protocol.Committed
