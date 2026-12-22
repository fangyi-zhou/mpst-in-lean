/- (*# CrashStop #*) -/
import Mpst.CrashStop.Async

namespace Example.CrashStop.General
open Mpst Mpst.CrashStop.Async Mpst.CrashStop.Async.Protocol

def ab : Scoped.Channel (Fin 3) := ⟨0, 1, by decide⟩
def bc : Scoped.Channel (Fin 3) := ⟨1, 2, by decide⟩
def reliable (r : Fin 3) := r != 0

/-- B notifies C of the outcome. C must merge three distinct inputs from B. -/
def choice : Global 3 String Unit 0 :=
  .branch ab (some "Yes") [] (.branch bc (some "Proceed") [] .end .nil)
    (.cons (some "No") [] (.branch bc (some "Cancel") [] .end .nil)
      (.cons none [] (.branch bc (some "Failed") [] .end .nil) .nil))

example : project reliable 0 choice = some
    (.branch (.send, 1) (some "Yes") [] .end (.cons (some "No") [] .end .nil)) := by decide

example : project reliable 1 choice = some
    (.branch (.receive, 0) (some "Yes") [] (.branch (.send, 2) (some "Proceed") [] .end .nil)
      (.cons (some "No") [] (.branch (.send, 2) (some "Cancel") [] .end .nil)
        (.cons none [] (.branch (.send, 2) (some "Failed") [] .end .nil) .nil))) := by decide

-- Inspect the reified graph's actual receive menu, ignoring its recursion binder.
def menu : Local 3 String Unit → List (Option String)
  | .mu body => match body with
    | .branch (.receive, 1) l _ _ rest => l :: rest.labels
    | _ => []
  | .branch (.receive, 1) l _ _ rest => l :: rest.labels
  | _ => []

#guard (((project reliable 2 choice).map menu).getD []).length == 3
#guard ["Proceed", "Cancel", "Failed"].all fun l =>
  ((project reliable 2 choice).map menu).getD [] |>.contains (some l)

theorem checked_choice : Committed.Checked reliable choice := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  native_decide

example :
    let R := fun i => reliable i = true
    let x := Committed.initialConfig reliable choice
    Safe R x ∧ DeadlockFree R x ∧ Live R x :=
  checked_choice.by_projection

-- C starts with a full merge. After A crashes, C's endpoint still
-- implements the selected recovery continuation without changing its menu.
example :
    ∃ h, Committed.transition (fun i => reliable i) (.crash 0)
      (fun _ => false, Scoped.Async.initial choice) (mark (fun _ => false) 0, h) ∧
      Committed.Associated (mark (fun _ => false) 0) h
        ((Committed.initialConfig reliable choice).fail 0) := by
  apply checked_choice.correspondence.forward (e := .crash 0)
  exact .crash (by decide) (show (Committed.initialConfig reliable choice).endpoint 0 =
    some (.branch (.send, 1) (some "Yes") [] .end (.cons (some "No") [] .end .nil)) from rfl)
    (by intro done; cases done)

def loop : Global 3 Bool Unit 0 :=
  .mu (.branch ab (some true) [] (.var 0) (.cons none [] .end .nil))

example : project reliable 0 loop = some (.mu (.branch (.send, 1) (some true) [] (.var 0) .nil)) :=
  rfl

example : project reliable 1 loop = some
    (.mu (.branch (.receive, 0) (some true) [] (.var 0) (.cons none [] .end .nil))) := rfl

example : project reliable 0 (.branch ab (some true) [] .end .nil : Global 3 Bool Unit 0) = none := rfl

example : Move .allBranches (fun r => reliable r) (fun _ => false) (.send (channel ab) (true, []))
    (Scoped.Async.initial loop)
    (.branch (.pending ab 0) (some true) [] (Scoped.Async.initial loop) (.cons none [] .end .nil)) :=
  .unfold (.send rfl .here)

theorem checked_loop : Committed.Checked reliable loop := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  decide

example : Live (fun i => reliable i) (Committed.initialConfig reliable loop) :=
  checked_loop.by_projection.2.2

abbrev Type2 := Local 2 Bool Unit
def narrow : Type2 := .branch (.send, 1) (some true) [] .end .nil
def wide : Type2 := .branch (.send, 1) (some true) [] .end (.cons (some false) [] .end .nil)

theorem strict_output : Below narrow wide := by
  apply Below.base
  refine .inr ⟨?_, Scoped.Local.Unambiguous.of_validated rfl (by decide)⟩
  rw [Scoped.Local.SyncSubtype, Scoped.Local.SyncSub.eq_1]
  refine ⟨_, _, ⟨_, .branch, rfl⟩, ⟨_, .branch, rfl⟩, .send ?_⟩
  intro alt mem
  simp [Scoped.Branches.alternatives] at mem
  subst alt
  refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
  rw [Scoped.Local.SyncSub.eq_1]
  exact ⟨_, _, ⟨_, .end, rfl⟩, ⟨_, .end, rfl⟩, .end⟩

abbrev V (_ : Unit) := Nat
def value : Process.Message Bool V := ⟨true, [()], (42, ())⟩
def writer : Program 2 Bool V := .send 1 (tag value) .stop
def reader : Program 2 Bool V :=
  .recv 0 (.cons (some true) [()] (fun _ => .stop) (.cons none [] (fun _ => .stop) .nil))
def net : Network 2 Bool V := ⟨fun r => if r = 0 then some writer else some reader, fun _ => some []⟩
def types : Config 2 Bool Unit := ⟨fun r => if r = 0 then
    some (.branch (.send, 1) (some true) [()] .end .nil)
  else some (.branch (.receive, 0) (some true) [()] .end (.cons none [] .end .nil)), fun _ => some []⟩

theorem typed : net.Typed types := by
  refine ⟨?_, fun _ => rfl⟩
  intro i
  simp only [net, types]
  split
  · exact .some (.send .here .stop)
  · exact .some (.recv (.cons (fun _ => .stop) (.cons (fun _ => .stop) .nil)))

def link : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
def sent := (net.advance 0 .stop).write link (some [value])

example : Network.Reduces (fun _ => False) (.send link value.erase) net sent :=
  .send (m := value) (show net.program 0 = some writer from rfl) .send

example : Network.Reduces (fun _ => False) (.recv link value.erase) sent
    ((sent.advance 1 .stop).write link (some [])) :=
  .recv (m := value) (rest := []) (show sent.program 1 = some reader from rfl) rfl (.recv (.here (payload := value.payload) (continuation := fun _ => .stop)))

example : Run (Network.Reduces (fun _ => False)) [.crash 0, .detect link] net
    ((net.fail 0).advance 1 .stop) :=
  .cons (.crash id (show net.program 0 = some writer from rfl) (by intro h; cases h))
    (.cons (.detect rfl (show (net.fail 0).program 1 = some reader from rfl)
      rfl (.recv (.there .here))) .empty)

def transfer : Global 2 Bool Unit 0 :=
  .branch ⟨0,1,by decide⟩ (some true) [()] .end (.cons none [] .end .nil)

theorem live_net : Network.SessionLive (fun _ => False) net := by
  have ok : Committed.Checked (fun _ => false) transfer := by
    refine ⟨rfl, by decide, rfl, ?_⟩
    decide
  have eq : Committed.initialConfig (fun _ => false) transfer = types := by
    unfold Committed.initialConfig types
    congr 1
    funext i
    match i with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => rfl
  rw [show (fun _ : Fin 2 => False) = (fun _ => false = true) by simp]
  exact ok.session_liveness (s := net) (by rw [eq]; exact typed)

/-- Remark 4.2. A pending sender with no further occurrence is absent,
    even when the failure map remembers its crash. -/
def pendingOnly : Runtime 3 String Unit 0 :=
  .branch (.pending ab 0) (some "Yes") [] .end .nil

example : ¬ Committed.CrashedRole (fun r => r == 0) pendingOnly 0 := by
  intro h
  exact h.1 ⟨by change (0 : Fin 3) ≠ 1; decide, trivial, trivial⟩

/-- The journal role set inspects even the unselected alternative.
    The committed queue traversal only follows the selected branch. -/
def pendingMenu : Runtime 3 String Unit 0 :=
  .branch (.pending ab 0) (some "Yes") [] .end
    (.cons (some "No") [] (.branch (.ready bc) (some "Cancel") [] .end .nil) .nil)

example : Committed.OccursIn 2 pendingMenu ∧
    Scoped.Async.Association.hasParticipant 2 pendingMenu = false := by
  exact ⟨fun off => off.2.2.1.1.2 rfl,by decide⟩

end Example.CrashStop.General
