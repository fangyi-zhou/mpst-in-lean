import Mpst.CrashStop.Async.Obligation

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {f : Failed n} {R : Fin n → Prop}
  {c : Scoped.Channel (Fin n)} {r : Fin n} {j k : Nat} {l : Option Label} {args : List SortName}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {e : Action n Label SortName} {P : Action n Label SortName → Prop}
  {s : Config n Label SortName}

variable {p : Path R Label SortName} {i : Nat}

def Occurs (p : Path R Label SortName) (i : Nat) (P : Action n Label SortName → Prop) :=
  ∃ e, P e ∧ p.Eventually i e

theorem Occurs.earlier (hit : Occurs p (i+1) P) : Occurs p i P := by
  obtain ⟨e, ok, j, le, eq⟩ := hit
  exact ⟨e, ok, j, by omega, eq⟩

theorem CanAct.eventually (can : CanAct r R (p.state i)) (fair : p.Fair) :
    Occurs p i (fun e => subject e = r) := by
  obtain ⟨e, t, rfl, ord, step⟩ := can
  cases e with
  | crash => exact (ord _ rfl).elim
  | send c m =>
    obtain ⟨msg, sent⟩ := fair.send i c m ⟨t, step⟩
    exact ⟨.send c msg, rfl, sent⟩
  | recv c m => exact ⟨_, rfl, fair.recv i c m ⟨t, step⟩⟩
  | detect c => exact ⟨_, rfl, fair.detect i c ⟨t, step⟩⟩

variable [DecidableEq Label] [DecidableEq SortName]

private def Discharges (f : Failed n) (p : Path R Label SortName)
    (P : Action n Label SortName → Prop) (k : Nat) :=
  ∀ ⦃i g⦄, Shape R f false g → Valid g → Associated f g (p.state i) → Bound f P k g → Occurs p i P

private theorem until_actor (smaller : ∀ m < k, Discharges f p P m)
    (shape : Shape R f false g) (valid : Valid g) (ok : Associated f g (p.state i))
    (b : Bound f P k g) (root : Root g r) (acts : Occurs p i (fun e => subject e = r)) :
    Occurs p i P := by
  obtain ⟨target, actor, j, le, event⟩ := acts
  generalize delay : j - i = d
  induction d using Nat.strongRecOn generalizing i g with
  | ind d ih =>
    have follows := p.follows i
    cases eq : p.event i with
    | none =>
      rw [eq] at follows
      have lt : i < j := by
        apply Nat.lt_of_le_of_ne le
        rintro rfl
        rw [eq] at event; contradiction
      apply Occurs.earlier
      exact ih _ (show j - (i+1) < d by omega) shape valid (by rw [follows.1]; exact ok) b root (by omega) (by omega)
    | some act =>
      rw [eq] at follows
      by_cases hit : P act
      · exact ⟨_, hit, i, Nat.le_refl _, eq⟩
      obtain ⟨h, move, next⟩ := ordinary_forward shape valid follows.2 ok follows.1
      have same : after f act = f := by
        cases act with
        | crash => exact (follows.2 _ rfl).elim
        | _ => rfl
      have sh := shape.step move
      rw [same] at sh
      have v := valid.step move
      cases move with
      | failure => exact (follows.2 _ rfl).elim
      | action ord _ step =>
        obtain ⟨bound, stay | ⟨m, lt, less⟩⟩ := b.advance ord hit step
        · obtain ⟨ne, kept⟩ := stay _ root
          have lt : i < j := by
            apply Nat.lt_of_le_of_ne le
            rintro rfl
            cases Option.some.inj (event.symm.trans eq)
            exact ne actor
          exact Occurs.earlier (ih _ (show j - (i+1) < d by omega) sh v next bound kept (by omega) (by omega))
        · exact Occurs.earlier (smaller m lt sh v next less)

theorem Bound.eventually (b : Bound f P k g) (shape : Shape R f false g)
    (valid : Valid g) (ok : Associated f g (p.state i)) (fair : p.Fair) : Occurs p i P := by
  suffices all : Discharges f p P k from all shape valid ok b
  clear b shape valid ok
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i g shape valid ok b
    cases g with
    | «end» => cases b
    | var x => exact Fin.elim0 x
    | mu body =>
      cases b with
      | loop inner =>
        exact ih _ (Nat.lt_succ_self _) shape.opened.relax valid.opened
          (ok.unfold (shape.opens_valid valid)) inner
    | branch phase _ _ _ _ =>
      have can : CanAct (rootActor phase) R (p.state i) := by
        cases phase with
        | ready => exact ready_enabled ok shape.1.1
        | pending => exact pending_enabled ok shape
      exact until_actor ih shape valid ok b rfl (can.eventually fair)

end Mpst.CrashStop.Async.Protocol.Committed
