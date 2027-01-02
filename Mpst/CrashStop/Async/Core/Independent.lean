import Mpst.CrashStop.Async.Core.Selected

namespace Mpst.CrashStop.Async.Protocol.Independent

def ab : Scoped.Channel (Fin 4) := ⟨0, 1, by decide⟩
def cd : Scoped.Channel (Fin 4) := ⟨2, 3, by decide⟩
def f : Failed 4 := fun _ => false
def reliable (i : Fin 4) := i ≠ 0
abbrev G := Runtime 4 Bool Unit 0
def other : G := .branch (.ready cd) (some true) [] .end .nil
def before : G := .branch (.pending ab 0) (some false) [] other (.cons none [] other .nil)
def afterSend : G := .branch (.pending ab 0) (some false) []
  (.branch (.pending cd 0) (some true) [] .end .nil) (.cons none [] other .nil)
def event : Action 4 Bool Unit := .send (channel cd) (true, [])

theorem moves : Move .selectedOnly reliable f event before afterSend :=
  .selected (by decide) rfl (.here (.send rfl .here))


def sends : Local 4 Bool Unit := .branch (.send, 3) (some true) [] .end .nil
def initial : Config 4 Bool Unit where
  endpoint i := some (if i = 0 then .end else if i = 1 then
      .branch (.receive, 0) (some false) [] .end (.cons none [] .end .nil)
    else if i = 2 then sends else .branch (.receive, 2) (some true) [] .end .nil)
  queue d := if d = channel ab then some [(false, [])] else some []

theorem associated : SelectedExact f before initial := by
  constructor
  · intro i; simp [initial, f]
  · intro r _
    have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> rfl
  · intro d; simp [initial]; split <;> simp
  · have empty : EmptyLive f (replaceAt initial.queue (channel ab) (some [])) := by
      intro d _
      simp [initial, replaceAt]
    exact .data .here (rest := []) rfl (.ready (by intro _; rfl) (.cons (.done empty) .nil))

theorem local_send : Enabled reliable initial event :=
  ⟨_, .send (show initial.endpoint (channel cd).sender = some sends from rfl) .selectHead⟩

def sent : G := .branch (.pending cd 0) (some true) [] .end .nil

/-- The uninvolved role C has to merge the two branch projections. -/
theorem branch_views : projectAt 2 sent = some .end ∧ projectAt 2 other = some sends :=
  ⟨rfl, rfl⟩

/-- No possible full merge can even be a common structural subtype. -/
theorem no_common : ¬ ∃ t : Local 4 Bool Unit,
    Scoped.Local.SyncSubtype t .end ∧ Scoped.Local.SyncSubtype t sends := by
  rintro ⟨t, left, right⟩
  have ready : Scoped.Local.Ready sends .send 3 := ⟨_, _, _, .selectHead⟩
  obtain ⟨_, _, _, step⟩ := left.ready_iff.mp (right.ready_iff.mpr ready)
  cases step

#guard (projectAt 2 afterSend).isNone

theorem unique {h} (move : Move .selectedOnly reliable f event before h) : h = afterSend := by
  unfold before at move
  generalize eq : event = e at move
  cases move with
  | recv | detect | crash => cases eq
  | pending _ impossible _ => cases impossible
  | selected _ _ one =>
    cases one with
    | here act =>
      cases act with
      | send _ atPos =>
        cases atPos with
        | here => rfl
        | there rest => cases rest
      | loss impossible _ => cases impossible
      | crash => cases eq
      | ready neq _ _ => cases eq; exact (neq rfl).elim

/-- Committing the view for every role except the blocked receiver restores C's
    and D's projections on the two pending messages in this witness. -/
def committedView (r : Fin 4) := if r = 1 then projectAt r afterSend else projectAt r sent

def localAfter := (initial.advance 2 .end).write (channel cd) (some [(true, [])])

theorem committed_match : Step reliable event initial localAfter ∧
    (∀ r, committedView r = localAfter.endpoint r) ∧ SelectedQueues f localAfter.queue afterSend := by
  refine ⟨.send (show initial.endpoint (channel cd).sender = some sends from rfl) .selectHead, ?_, ?_⟩
  · intro r
    have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> rfl
  · refine .data .here (rest := []) rfl (.data .here (rest := []) rfl (.done ?_))
    intro d _
    simp only [localAfter, Config.write, Config.advance, replaceAt, initial]
    grind

end Mpst.CrashStop.Async.Protocol.Independent
