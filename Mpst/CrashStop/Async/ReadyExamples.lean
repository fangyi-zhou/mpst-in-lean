import Mpst.CrashStop.Async.ReadyForward
import Mpst.CrashStop.Async.Independent

namespace Mpst.CrashStop.Async.Protocol.Committed.ReadyExample
open Independent

/-- C may send to D before A has chosen between data and failure. -/
def start : G := .branch (.ready ab) (some false) [] other (.cons none [] other .nil)
def buffered : G := .branch (.ready ab) (some false) [] sent (.cons none [] sent .nil)
def done : G := .branch (.ready ab) (some false) [] .end (.cons none [] .end .nil)
def read : Action 4 Bool Unit := .recv (channel cd) (true, [])

private theorem send_unique {h} (move : Move .selectedOnly reliable f event other h) :
    h = sent := by
  unfold other at move
  generalize eq : event = e at move
  cases move with
  | crash => cases eq
  | loss bad => cases bad
  | ready ne => subst e; exact (ne rfl).elim
  | send _ pos =>
    cases pos with
    | here => rfl
    | there tail => cases tail

private theorem read_unique {h} (move : Move .selectedOnly reliable f read sent h) :
    h = .end := by
  unfold sent at move
  generalize eq : read = e at move
  cases move with
  | crash | detect => cases eq
  | pending _ bad => cases bad
  | selected ne => subst e; exact (ne rfl).elim
  | recv pos => cases pos; rfl

private def choice (g : G) : G :=
  .branch (.ready ab) (some false) [] g (.cons none [] g .nil)

private theorem choice_unique {g h q : G} {e : Action 4 Bool Unit}
    (ordinary : Ordinary e) (src : subject e ≠ ab.sender)
    (unique : ∀ {u}, Move .selectedOnly reliable f e g u → u = h)
    (move : Reduces reliable f e (choice g) q) : q = choice h := by
  have both {u us} (moves : All .selectedOnly reliable f e
      (.cons (some false) [] g (.cons none [] g .nil)) (.cons (some false) [] u us)) :
      u = h ∧ us = .cons none [] h .nil := by
    cases moves with
    | cons a rest =>
      cases rest with
      | cons b tail =>
        cases tail
        rw [unique a, unique b]
        exact ⟨rfl, rfl⟩
  cases move with
  | failure => exact (ordinary _ rfl).elim
  | action _ _ act =>
    unfold choice at act
    cases act with
    | crash => exact (ordinary _ rfl).elim
    | send | loss => exact (src rfl).elim
    | ready _ _ moves =>
      obtain ⟨rfl, rfl⟩ := both moves
      rfl

private theorem through_choice {g h : G} {e : Action 4 Bool Unit}
    (ordinary : Ordinary e) (src : subject e ≠ ab.sender) (dst : subject e ≠ ab.receiver)
    (child : ActorForward reliable f e g)
    (unique : ∀ {u}, Move .selectedOnly reliable f e g u → u = h)
    (plain : Plain (subject e) (choice g))
    (after : Plain (subject e) (choice h) ∧ (project (subject e) (choice h)).isSome)
    (idle : ∀ r, subject e ≠ r → project r (choice g) = project r (choice h)) :
    Forward reliable f e (choice g) := by
  apply ActorForward.forward _ ordinary
  · intro q move r _ otherRole
    rw [choice_unique ordinary src unique move]
    exact Retains.of_eq (idle _ otherRole)
  · apply actor_ready ordinary src dst plain
    · intro _ _ _ _ pos
      cases pos with
      | here => exact child
      | there later =>
        cases later with
        | here => exact child
        | there bad => cases bad
    · intro u us moves
      have eq := choice_unique ordinary src unique
        (.action ordinary rfl (.ready src dst moves))
      rw [eq]
      exact after

theorem send_forward : Forward reliable f event start := by
  apply through_choice (h := sent) (by intro _ eq; cases eq) (by decide) (by decide)
    (actor_send rfl) send_unique rfl ⟨rfl, rfl⟩
  intro r ne
  change 2 ≠ r at ne
  have roles : r = 0 ∨ r = 1 ∨ r = 3 := by omega
  rcases roles with rfl | rfl | rfl <;> rfl

theorem read_forward : Forward reliable f read buffered := by
  apply through_choice (h := .end) (by intro _ eq; cases eq) (by decide) (by decide)
    (actor_delivery rfl) read_unique rfl ⟨rfl, rfl⟩
  intro r ne
  change 3 ≠ r at ne
  have roles : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases roles with rfl | rfl | rfl <;> rfl

def initialState : Config 4 Bool Unit where
  endpoint r := some (if r = 0 then .branch (.send, 1) (some false) [] .end .nil
    else if r = 1 then .branch (.receive, 0) (some false) [] .end (.cons none [] .end .nil)
    else if r = 2 then sends else .branch (.receive, 2) (some true) [] .end .nil)
  queue _ := some []

theorem initial_exact : Exact f start initialState := by
  constructor
  · intro i; simp [initialState, f]
  · intro i _
    have roles : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases roles with rfl | rfl | rfl | rfl <;> rfl
  · intro d; simp [initialState]
  · have inner : SelectedQueues f initialState.queue other :=
      .ready (fun _ => rfl) (.cons (.done (fun _ _ => rfl)) .nil)
    exact .ready (fun _ => rfl) (.cons inner (.cons inner .nil))

/-- Both C and D finish while the A-to-B choice remains open. -/
theorem before_choice :
    ∃ t, Run (transition reliable) [event, read] (f, start) (f, done) ∧
      Run (Step reliable) [event, read] initialState t ∧ Associated f done t := by
  let mid := (initialState.advance 2 .end).write (channel cd) (some [(true, [])])
  let t := (mid.advance 3 .end).write (channel cd) (some [])
  have output : Step reliable event initialState mid :=
    .send (show initialState.endpoint 2 = some sends from rfl) .selectHead
  have input : Step reliable read mid t :=
    .recv (show mid.endpoint 3 = some (.branch (.receive, 2) (some true) [] .end .nil) from rfl)
      (rest := []) rfl .selectHead
  obtain ⟨h, send, assoc⟩ := send_forward initial_exact.associated output
  have first : h = buffered := choice_unique (by intro _ eq; cases eq) (by decide) send_unique send
  subst h
  obtain ⟨h, receive, final⟩ := read_forward assoc input
  have last : h = done := choice_unique (by intro _ eq; cases eq) (by decide) read_unique receive
  subst h
  exact ⟨t, .cons (middle := (f, buffered)) ⟨send, rfl⟩
    (.cons (middle := (f, done)) ⟨receive, rfl⟩ .empty), .cons output (.cons input .empty), final⟩

end Mpst.CrashStop.Async.Protocol.Committed.ReadyExample
