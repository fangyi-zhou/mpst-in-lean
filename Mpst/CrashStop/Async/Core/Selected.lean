import Mpst.CrashStop.Async.Core.Pending

namespace Mpst.CrashStop.Async.Protocol

variable {n : Nat} {Label SortName : Type}

/- Candidate alternative to A4. Ready choices still impose the same obligations
   on every continuation. Pending choices inspect the committed branch only. -/
mutual
  inductive SelectedQueues (f : Failed n) :
      Buffers n Label SortName → Runtime n Label SortName 0 → Prop where
    | done : EmptyLive f q → SelectedQueues f q .end
    | loop : EmptyLive f q → SelectedQueues f q (.mu body)
    | ready {c : Scoped.Channel (Fin n)} :
        (f c.receiver = false → q (channel c) = some []) →
        SelectedAll f q (.cons l sorts g gs) → SelectedQueues f q (.branch (.ready c) l sorts g gs)
    | detect {c : Scoped.Channel (Fin n)} :
        Scoped.Async.At none [] next j (.cons l sorts g gs) →
        q (channel c) = some [] → SelectedQueues f q next →
        SelectedQueues f q (.branch (.pending c j) l sorts g gs)
    | data {c : Scoped.Channel (Fin n)} :
        Scoped.Async.At (some label) args next j (.cons l sorts g gs) →
        q (channel c) = some ((label, args) :: rest) →
        SelectedQueues f (replaceAt q (channel c) (some rest)) next →
        SelectedQueues f q (.branch (.pending c j) l sorts g gs)

  inductive SelectedAll (f : Failed n) :
      Buffers n Label SortName → Menu n Label SortName 0 → Prop where
    | nil : SelectedAll f q .nil
    | cons : SelectedQueues f q g → SelectedAll f q gs → SelectedAll f q (.cons l sorts g gs)
end

theorem SelectedAll.atIndex {f : Failed n} {q : Buffers n Label SortName} {gs l args g j}
    (all : SelectedAll f q gs) (choice : Scoped.Async.At l args g j gs) : SelectedQueues f q g := by
  induction choice with
  | here => cases all with | cons h _ => exact h
  | there _ ih => cases all with | cons _ rest => exact ih rest

mutual
  theorem Aligned.selected {f : Failed n} {q : Buffers n Label SortName} {g}
      (h : Aligned f q g) : SelectedQueues f q g := by
    cases h with
    | done empty => exact .done empty
    | loop empty => exact .loop empty
    | ready empty children => exact .ready empty children.selected
    | detect choice empty children => exact .detect choice empty (children.selected.atIndex choice)
    | data choice head children => exact .data choice head (children.selected.atIndex choice)
  theorem AlignedAll.selected {f : Failed n} {q : Buffers n Label SortName} {gs}
      (h : AlignedAll f q gs) : SelectedAll f q gs := by
    cases h with
    | nil => exact .nil
    | cons head tail => exact .cons head.selected tail.selected
end

structure SelectedExact [DecidableEq Label] [DecidableEq SortName] (f : Failed n)
    (g : Runtime n Label SortName 0) (x : Config n Label SortName) : Prop where
  stopped : ∀ r, x.endpoint r = none ↔ f r = true
  projection : ∀ r, f r = false → projectAt r g = x.endpoint r
  available : Available x
  aligned : SelectedQueues f x.queue g

theorem Exact.selected [DecidableEq Label] [DecidableEq SortName] {f : Failed n}
    {g : Runtime n Label SortName 0} {x : Config n Label SortName} (h : Exact f g x) :
    SelectedExact f g x := ⟨h.stopped, h.projection, h.available, h.aligned.selected⟩

namespace Pending

def sentBoth := (middle.advance 0 .end).write link (some [(false, []), (true, [])])

theorem matched :
    SelectedExact up pending middle ∧ Move .selectedOnly trusted up pong pending both ∧
    Step trusted pong middle sentBoth ∧ SelectedExact up both sentBoth := by
  refine ⟨exact_middle.selected, selected_send, ?_, ?_⟩
  · exact .send (show middle.endpoint link.sender = some out from rfl) .selectHead
  · constructor
    · intro r
      have two : r = 0 ∨ r = 1 := by omega
      rcases two with rfl | rfl <;> simp [sentBoth, Config.write, Config.advance, replaceAt, middle, up]
    · intro r _
      have two : r = 0 ∨ r = 1 := by omega
      rcases two with rfl | rfl <;> rfl
    · exact Step.available (R := trusted) (e := pong)
        (.send (show middle.endpoint link.sender = some out from rfl) .selectHead) exact_middle.available
    · refine .data .here (rest := [(true, [])]) rfl (.data .here (rest := []) rfl (.done ?_))
      intro d _
      simp only [sentBoth, Config.write, Config.advance, replaceAt, middle, link]
      split <;> simp_all

end Pending
end Mpst.CrashStop.Async.Protocol
