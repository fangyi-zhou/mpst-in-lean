import Mpst.CrashStop.Async.Liveness.FairProgress

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {f : Failed n} {R : Fin n → Prop}
  {c : Scoped.Channel (Fin n)} {r : Fin n} {j k : Nat} {l : Option Label} {args : List SortName}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {e : Action n Label SortName} {P : Action n Label SortName → Prop}
  {s : Config n Label SortName}

variable {q : Buffers n Label SortName} {d : Cfsm.Channel n}
  {m : Message Label SortName} {rest : List (Message Label SortName)}

private theorem queued_bound (aligned : SelectedQueues f q g) (live : f d.receiver = false)
    (head : q d = some (m :: rest)) : ∃ k, Bound f (· = .recv d m) k g := by
  induction aligned using SelectedQueues.rec
    (motive_2 := fun q gs _ => q d = some (m :: rest) →
      ∀ ⦃a sorts u i⦄, At a sorts u i gs → ∃ k, Bound f (· = .recv d m) k u) with
  | done empty | loop empty => rw [empty d live] at head; cases head
  | ready _ _ ih =>
    obtain ⟨_, all⟩ := bound_menu (ih head)
    exact ⟨_, .ready all⟩
  | detect pos _ _ ih =>
    obtain ⟨_, b⟩ := ih head
    exact ⟨_, .pending pos b⟩
  | @data _ _ _ _ _ _ _ _ _ _ c pos front _ ih =>
    by_cases same : d = channel c
    · subst d
      cases List.cons.inj (Option.some.inj (head.symm.trans front)) |>.1
      exact ⟨0, .input pos rfl⟩
    · obtain ⟨_, b⟩ := ih (by simp [replaceAt, same, head])
      exact ⟨_, .pending pos b⟩
  | nil => contradiction
  | cons _ _ ih tail =>
    rename_i eq a sorts u i pos
    cases pos with
    | here => exact ih eq
    | there idx => exact tail eq idx

variable [DecidableEq Label] [DecidableEq SortName] {p : Path R Label SortName} {i : Nat}

theorem Realized.drain (ok : Realized R (p.state i)) (fair : p.Fair)
    (head : (p.state i).queue d = some (m :: rest)) : p.Eventually i (.recv d m) := by
  obtain ⟨f, g, shape, valid, assoc⟩ := ok
  have live : f d.receiver = false := by
    cases eq : f d.receiver with
    | false => rfl
    | true =>
      rw [(assoc.available d).mpr ((assoc.stopped _).mpr eq)] at head
      cases head
  obtain ⟨_, b⟩ := queued_bound assoc.queues live head
  obtain ⟨_, rfl, read⟩ := b.eventually shape valid assoc fair
  exact read

end Mpst.CrashStop.Async.Protocol.Committed
