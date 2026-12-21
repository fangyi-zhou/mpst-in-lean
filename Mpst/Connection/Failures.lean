import Mpst.Connection.Obstruction
import Mpst.Connection.Search
import Mpst.Connection.Correspondence

namespace Mpst.Connection.Splice
open Choreography

def beforeRead := switchPath ++ [write A D 6, write A B 1]
def readAB : E := .data ⟨.receive,⟨A,B,by decide⟩,1⟩
def kick := write B C 6

theorem allowed : Compatible source (beforeRead ++ [readAB]) :=
  witness (fuel := 35) (by native_decide)

theorem forbidden : ¬ Compatible source (switchPath ++ [kick]) := by
  rintro ⟨w, path, fits⟩
  have bad : search true 35 source (fun r => observed r (switchPath ++ [kick])) = false := by
    native_decide
  exact Bool.false_ne_true (bad.symm.trans (possible path fits 35))

def after (tr : List E) := (Check.replay (some 1) tr start).getD start

theorem played : Check.replay (some 1) beforeRead start = some (after beforeRead) := by
  native_decide

theorem switch_compatible : Compatible source switchPath := by
  have pre : Compatible source beforeRead := allowed.prefix
  exact pre.prefix

theorem kicked : Check.replay (some 1) (switchPath ++ [kick]) start =
    some (after (switchPath ++ [kick])) := by native_decide

theorem endpoint_disabled : Check.Valid (after beforeRead) ∧
    Check.fire (some 1) (after beforeRead) readAB = none := by native_decide

theorem queue_enabled : ∀ c ∈ Check.channels 5, (Check.nextQueue (some 1) readAB c
    ((after beforeRead).queue c)).isSome := by native_decide


theorem no_forward : ¬ Forward source locals (some 1) := by
  intro f
  let s := after beforeRead
  let q : Queues 5 Nat := fun c =>
    (Check.nextQueue (some 1) readAB c (s.queue c)).get (queue_enabled c (Check.channels_all c))
  have h : Related source locals (some 1) ⟨beforeRead, s.queue⟩ s :=
    ⟨allowed.prefix, rfl, Check.replay_run played⟩
  have step : Move source (some 1) readAB ⟨beforeRead, s.queue⟩
      ⟨beforeRead ++ [readAB], q⟩ :=
    ⟨rfl, allowed, fun c => Check.nextQueue_iff.mp (Option.some_get _).symm⟩
  obtain ⟨_, move, _⟩ := f h step
  have impossible := endpoint_disabled.2.symm.trans ((Check.fire_iff endpoint_disabled.1).mpr move)
  contradiction

theorem no_backward : ¬ Backward source locals (some 1) := by
  intro b
  have run := Check.replay_run (ls := locals) kicked
  obtain ⟨s, prefixRun, suffixRun⟩ := Run.split_append switchPath run
  cases suffixRun; rename_i step tail
  have h : Related source locals (some 1) ⟨switchPath, s.queue⟩ s := ⟨switch_compatible, rfl, prefixRun⟩
  obtain ⟨_, move, _⟩ := b h step
  exact forbidden (move.record ▸ move.path)

theorem separation : compile source = some (endpoints locals) ∧
    Safe (endpoints locals) (some 1) ∧ Progress (endpoints locals) (some 1) ∧
    ¬ Forward source locals (some 1) ∧ ¬ Backward source locals (some 1) :=
  ⟨projected, bounded.1, bounded.2, no_forward, no_backward⟩

end Mpst.Connection.Splice
