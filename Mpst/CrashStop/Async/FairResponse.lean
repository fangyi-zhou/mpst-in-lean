import Mpst.CrashStop.Async.FairProgress
import Mpst.Process.AsyncSchedule

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {f : Failed n} {R : Fin n → Prop}
  {c : Scoped.Channel (Fin n)} {r : Fin n} {j k : Nat} {l : Option Label} {args : List SortName}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {e : Action n Label SortName} {P : Action n Label SortName → Prop}
  {s : Config n Label SortName}

theorem Exposure.bound (seen : Exposure r g) (live : f r = false) :
    ∃ k, Bound f (fun e => subject e = r) k g := by
  induction seen with
  | principal who =>
    rcases who with rfl | rfl
    · exact ⟨0, .send (fun _ => rfl)⟩
    · exact ⟨1, .await live (fun _ eq => eq)⟩
  | receiver eq => exact ⟨0, .receiver (fun _ same => same.trans eq.symm)⟩
  | selected _ pos _ ih =>
    obtain ⟨_, b⟩ := ih
    exact ⟨_, .pending pos b⟩
  | hidden _ _ _ ih =>
    obtain ⟨_, all⟩ := bound_menu ih
    exact ⟨_, .ready all⟩
  | loop _ ih =>
    obtain ⟨_, b⟩ := ih
    exact ⟨_, .loop b⟩

variable {p : Path R Label SortName} {i : Nat} {d : Cfsm.Channel n}

private theorem response_of_actor (wait : Waiting (p.state i) d)
    (acts : Occurs p i (fun e => subject e = d.receiver)) :
    (∃ m, p.Eventually i (.recv d m)) ∨ p.Eventually i (.detect d) := by
  apply Classical.byContradiction
  intro absent
  have idle (j : Nat) (le : i ≤ j) (waiting : Waiting (p.state j) d)
      {act} (eq : p.event j = some act) : subject act ≠ d.receiver := by
    intro who
    obtain ⟨_, _, _, _, on, inp⟩ := waiting
    have follows := p.follows j
    rw [eq] at follows
    have step := follows.1
    generalize p.state (j+1) = t at step
    cases step with
    | crash => exact follows.2 _ rfl
    | send live out =>
      simp only [subject] at who
      rw [who] at live
      cases Option.some.inj (on.symm.trans live)
      cases (out.direction_peer inp).1
    | @recv _ c _ _ _ m live _ read | @detect _ c _ _ _ live _ read =>
      simp only [subject] at who
      rw [who] at live
      cases Option.some.inj (on.symm.trans live)
      have same : c = d := by
        have src := (read.direction_peer inp).2
        cases c; cases d; simp_all only
      subst c
      first | exact absent (.inl ⟨_, j, le, eq⟩) | exact absent (.inr ⟨j, le, eq⟩)
  obtain ⟨act, who, j, le, eq⟩ := acts
  apply idle j le _ eq who
  clear eq
  induction le with
  | refl => exact wait
  | @step j le ih =>
    have follows := p.follows j
    cases evt : p.event j <;> rw [evt] at follows
    · rw [follows.1]; exact ih
    · have same := untouched_endpoint follows.1 follows.2 (idle j le ih evt)
      simpa only [Waiting, same] using ih

variable [DecidableEq Label] [DecidableEq SortName]

theorem Realized.respond (ok : Realized R (p.state i)) (fair : p.Fair)
    (wait : Waiting (p.state i) d) :
    (∃ m, p.Eventually i (.recv d m)) ∨ p.Eventually i (.detect d) := by
  apply response_of_actor wait
  obtain ⟨f, g, shape, valid, assoc⟩ := ok
  obtain ⟨_, _, _, _, on, inp⟩ := wait
  have live := assoc.active on
  obtain ⟨_, b, eq, pr, sub⟩ := assoc.implements live
  cases Option.some.inj (on.symm.trans eq)
  have running : ¬ Scoped.Local.Exposes b .end := by
    intro done
    obtain ⟨_, exp, head⟩ := inp.exposes
    cases (sub.ended done).unique exp
    cases head
  obtain ⟨_, bound⟩ := ((candidate_of_project pr).exposure shape valid running).bound live
  exact bound.eventually shape valid assoc fair

end Mpst.CrashStop.Async.Protocol.Committed
