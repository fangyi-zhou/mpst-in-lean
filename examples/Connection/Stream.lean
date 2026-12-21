import Mpst.Connection.PromptCheck
import Mpst.Connection.Infer
import Mpst.Connection.Complete

namespace Mpst.Connection.Examples.Stream
open Check Choreography

def ab : Cfsm.Channel 2 := ⟨0,1,by decide⟩
def source : Global 2 Bool 0 :=
  single (.connect ab true) (.mu (.branch () (.message ab false) [] (.var 0) .nil))

def writer : Ty 2 Bool := .mu (.branch () (.send 1 false) [] (.var 0) .nil)
def reader : Ty 2 Bool := .mu (.branch () (.recv 0 false) [] (.var 0) .nil)
def locals : Family 2 Bool := fun r =>
  if r = 0 then single (.request 1 true) writer else single (.accept 0 true) reader

theorem compiled : compile source = some (endpoints locals) := by
  apply compile_iff.mpr
  decide

theorem correspondence (k : Capacity) : Forward source locals k ∧ Backward source locals k :=
  projected_correspondence compiled k

abbrev M := endpoints locals
def connected (m : Nat) : Check.State 2 Bool :=
  ⟨fun r => if r = 0 then writer else reader,
   fun d => some (if d = ab then List.replicate m false else [])⟩

def hello := Event.connect ab true
def put : Event 2 Bool := .data ⟨.send, ab, false⟩
def take := input ab false

def table : Table 2 Bool where
  size := 3
  start := 0
  state i := match i.val with
    | 0 => initial M
    | 1 => connected 0
    | _ => connected 1
  out i := match i.val with
    | 0 => [(hello, 1)]
    | 1 => [(put, 2)]
    | _ => [(take, 1)]

theorem bounded : table.verify locals (some 1) 3 := by decide
theorem prompt : table.promptCheck locals := by decide

theorem unbounded : Safe M none ∧ Progress M none :=
  table.unbounded bounded prompt

theorem open_link : Step M (some 1) hello (initial M) (connected 0) :=
  (fire_iff (by decide : Valid (initial M))).mp (by decide)

theorem first_send : Step M (some 1) put (connected 0) (connected 1) :=
  (fire_iff (by decide : Valid (connected 0))).mp (by decide)

theorem overflow : ¬ NoOverflow M (some 1) := by
  intro no
  have path : Reach M (some 1) (initial M) (connected 1) :=
    ⟨_, .cons open_link (.cons first_send .empty)⟩
  have send : Offers M (connected 1) ab.sender (.send ab.receiver false) :=
    ⟨writer, LocalStep.unfold (.choose .here)⟩
  have room := no path ab false [false] send (by decide) (by decide) 1 rfl
  exact Nat.lt_irrefl _ room

theorem append (m : Nat) : Step M none put (connected m) (connected (m+1)) := by
  refine ⟨first_send.controls, fun d => ?_⟩
  by_cases eq : d = ab
  · subst d
    simp [connected, put, QueueRule, Room, List.replicate_succ']
  · simp [connected, put, QueueRule, eq]

theorem arbitrary_backlog (m : Nat) : Reach M none (initial M) (connected m) := by
  induction m with
  | zero => exact ⟨_, .cons open_link.unbounded .empty⟩
  | succ m ih =>
    obtain ⟨_, run⟩ := ih
    exact ⟨_, run.append (.cons (append m) .empty)⟩

end Mpst.Connection.Examples.Stream
