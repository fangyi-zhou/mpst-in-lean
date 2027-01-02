import Mpst.CrashStop.Async.Core.Subtyping

/- See Mpst/CrashStop/PENDING.md for the reading of Figure 7. -/
namespace Mpst.CrashStop.Async.Protocol.Pending

/-- Two data interactions, each with a terminating recovery branch. -/
def ab : Scoped.Channel (Fin 2) := ⟨0, 1, by decide⟩
def link := channel ab
def up : Failed 2 := fun _ => false
def trusted (r : Fin 2) := r = 1

abbrev G := Runtime 2 Bool Unit 0
abbrev L := Local 2 Bool Unit

def source : Global 2 Bool Unit 0 :=
  .branch ab (some false) []
    (.branch ab (some true) [] .end (.cons none [] .end .nil))
    (.cons none [] .end .nil)

def second : G := .branch (.ready ab) (some true) [] .end (.cons none [] .end .nil)
def pending : G := .branch (.pending ab 0) (some false) [] second (.cons none [] .end .nil)
def both : G := .branch (.pending ab 0) (some false) []
  (.branch (.pending ab 0) (some true) [] .end (.cons none [] .end .nil))
  (.cons none [] .end .nil)

def out : L := .branch (.send, 1) (some true) [] .end .nil
def inp : L := .branch (.receive, 0) (some false) []
  (.branch (.receive, 0) (some true) [] .end (.cons none [] .end .nil))
  (.cons none [] .end .nil)

def middle : Config 2 Bool Unit :=
  ⟨fun i => if i = 0 then some out else some inp,
   fun d => if d = link then some [(false, [])] else some []⟩

def ping : Action 2 Bool Unit := .send link (false, [])
def pong : Action 2 Bool Unit := .send link (true, [])

theorem first : Move .allBranches trusted up ping (Scoped.Async.initial source) pending :=
  .send rfl .here

theorem second_send : Enabled trusted middle pong :=
  ⟨_, .send (show middle.endpoint link.sender = some out from rfl) .selectHead⟩

theorem blocked {h} : ¬ Move .allBranches trusted up pong pending h := by
  intro move
  unfold pending at move
  generalize he : pong = e at move
  cases move with
  | pending _ _ all =>
    cases all with
    | cons _ tail =>
      cases tail with
      | cons ended _ => cases ended <;> cases he
  | selected _ eq _ => cases eq
  | recv | detect | crash => cases he

theorem selected_send : Move .selectedOnly trusted up pong pending both :=
  .selected (by decide) rfl (.here (.send rfl .here))

theorem projected : ∀ r, projectAt r pending = middle.endpoint r := by
  intro r
  have cases2 : r = 0 ∨ r = 1 := by omega
  rcases cases2 with rfl | rfl <;> rfl


def start : Config 2 Bool Unit :=
  ⟨fun i => if i = 0 then some (.branch (.send, 1) (some false) [] out .nil) else some inp,
    fun _ => some []⟩

theorem initial_projection (r : Fin 2) :
    project (fun i => i == 1) r source = start.endpoint r := by
  have cases2 : r = 0 ∨ r = 1 := by omega
  rcases cases2 with rfl | rfl <;> rfl

theorem reachable : Step trusted ping start middle := by
  have eq : middle = (start.advance 0 out).write link (some [(false, [])]) := by
    unfold middle Config.write Config.advance start
    congr 1
    funext i
    simp [replaceAt]
    split <;> simp_all
  rw [eq]
  exact .send (show start.endpoint link.sender =
    some (.branch (.send, 1) (some false) [] out .nil) from rfl) .selectHead

theorem exact_middle : Exact up pending middle where
  stopped := by intro r; simp [middle, up]; split <;> simp
  projection := fun r _ => projected r
  available := by intro d; simp [middle]; split <;> simp <;> split <;> simp
  aligned := by
    have empty : EmptyLive up (replaceAt middle.queue link (some [])) := by
      intro d _
      simp [replaceAt, middle]
    exact .data (j := 0) .here (rest := []) rfl
      (.cons (.ready (by intro _; rfl)
        (.cons (.done empty) (.cons (.done empty) .nil))) (.cons (.done empty) .nil))

theorem associated : Associated up pending middle := by
  refine ⟨middle, exact_middle, ⟨?_, rfl⟩⟩
  intro r
  cases middle.endpoint r with
  | none => exact .none
  | some => exact .some (.base (.inl rfl))

theorem counterexample : Associated up pending middle ∧ Enabled trusted middle pong ∧
    ¬ ∃ h, Move .allBranches trusted up pong pending h :=
  ⟨associated, second_send, fun ⟨_, move⟩ => blocked move⟩

/-- Changing GR-Ctx-ii alone leaves the idle crash branch incompatible with A4. -/
theorem queues_block_repair {q : Buffers 2 Bool Unit}
    (head : q link = some [(false, []), (true, [])]) : ¬ Aligned up q both := by
  intro aligned
  cases aligned with
  | detect atPos _ _ => cases atPos
  | data atPos fifo children =>
    cases atPos
    change q link = _ at fifo
    rw [head, Option.some.injEq, List.cons.injEq] at fifo
    obtain ⟨_, rfl⟩ := fifo
    cases children with
    | cons _ tail =>
      cases tail with
      | cons done _ =>
        cases done with
        | done empty =>
          have bad := empty link rfl
          simp [replaceAt, link] at bad

end Mpst.CrashStop.Async.Protocol.Pending
