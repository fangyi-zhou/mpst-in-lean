import Mpst.Connection.Certificate
import Mpst.Connection.Splice
import Std.Data.HashMap

namespace Mpst.Connection.Splice

open Check
abbrev World := State 5 Nat
def locals (r : R) : T := (BinderPolicy.draft.project source r).getD .end
def start : World := initial (endpoints locals)

/-- Materialise pointwise updates so lookup cost does not grow with the path. -/
def save (s : World) : World :=
  let controls := Vector.ofFn s.ctrl
  let qs := Vector.ofFn fun i : R => Vector.ofFn fun j : R =>
    if h : i = j then none else s.queue ⟨i,j,h⟩
  ⟨fun r => controls.get r, fun d => (qs.get d.sender).get d.receiver⟩

def inventory (r : R) :=
  Nat.repeat (fun xs : List T =>
    (xs ++ xs.flatMap (fun t => (menu t).map Prod.snd)).eraseDups) 40 [locals r]

abbrev Key := List Nat × List (Buffer Nat)

def key (pool : Vector (List T) 5) (s : World) : Key :=
  ((List.finRange 5).map fun r => (pool.get r).idxOf (s.ctrl r),
   (channels 5).map s.queue)

/-- Candidate generation only. Even an index collision or incomplete
    inventory must pass the full transition equality in Table.verify. -/
def generate (fuel : Nat) : Table 5 Nat := Id.run do
  let pool := Vector.ofFn inventory
  let init := save start
  let mut states := #[init]
  let mut seen : Std.HashMap Key Nat := (∅ : Std.HashMap Key Nat).insert (key pool init) 0
  let mut rows : Array (List (Event 5 Nat × Nat)) := #[]
  for i in [:fuel] do
    let some s := states[i]? | break
    let mut row := []
    for (a,u) in moves (some 1) s do
      let t := save u
      let stamp := key pool t
      let j := seen.getD stamp states.size
      if j == states.size then
        states := states.push t
        seen := seen.insert stamp j
      row := (a,j) :: row
    rows := rows.push row.reverse
  let size := max 1 states.size
  return ⟨size, ⟨0, by unfold size; omega⟩, fun i => states[i.val]?.getD init,
    fun i => (rows[i.val]?.getD []).map fun (a,j) =>
      (a, ⟨j % size, Nat.mod_lt _ (by unfold size; omega)⟩)⟩

def graph := generate 2500

abbrev E := Event 5 Nat

def transmit (c : Cfsm.Channel 5) (l : Nat) : List E :=
  [.data ⟨.send,c,l⟩, .data ⟨.receive,c,l⟩]

def broadcast (l : Nat) : List E :=
  transmit ⟨H,A,by decide⟩ l ++ transmit ⟨H,B,by decide⟩ l ++
  transmit ⟨H,C,by decide⟩ l ++ transmit ⟨H,D,by decide⟩ l

def setup : List E :=
  [⟨A,B,by decide⟩, ⟨B,C,by decide⟩, ⟨C,D,by decide⟩, ⟨D,A,by decide⟩,
   ⟨A,C,by decide⟩, ⟨H,A,by decide⟩, ⟨H,B,by decide⟩, ⟨H,C,by decide⟩,
   ⟨H,D,by decide⟩].map fun c => Event.connect c 0

def switchPath : List E :=
  setup ++ broadcast 11 ++ transmit ⟨H,A,by decide⟩ 14 ++ transmit ⟨H,C,by decide⟩ 14 ++
    transmit ⟨H,A,by decide⟩ 15 ++ transmit ⟨H,C,by decide⟩ 15 ++ broadcast 10

def write (x y : R) (l : Nat) (ne : x ≠ y := by decide) : E :=
  .data ⟨.send,⟨x,y,ne⟩,l⟩

/-- The writers take their second sends before either first message
    has been received. Both then wait for acknowledgements. -/
def stuckTrace : List E :=
  switchPath ++ transmit ⟨A,D,by decide⟩ 6 ++ transmit ⟨B,C,by decide⟩ 6 ++
    [write A B 1, write B C 1, write C D 1, write D A 1, write A B 2, write C D 2]

theorem projected : BinderPolicy.draft.compile source = some (endpoints locals) := by
  apply (BinderPolicy.compile_iff .draft).mpr
  native_decide

theorem checked : graph.verify locals (some 1) 22 := by native_decide

theorem bounded : Safe (endpoints locals) (some 1) ∧ Progress (endpoints locals) (some 1) :=
  graph.verified checked

theorem two : ¬ Safe (endpoints locals) (some 2) ∧ ¬ Progress (endpoints locals) (some 2) :=
  refuted (trace := stuckTrace) (by native_decide)

theorem unbounded : ¬ Safe (endpoints locals) none ∧ ¬ Progress (endpoints locals) none :=
  refuted (trace := stuckTrace) (by native_decide)

theorem draft_accepted : (BinderPolicy.draft.compile source).isSome := by
  rw [projected]; rfl

theorem counterexample :
    ∃ g : G 0, ∃ M, BinderPolicy.draft.compile g = some M ∧ Safe M (some 1) ∧ Progress M (some 1) ∧
      ¬ Safe M none ∧ ¬ Progress M none :=
  ⟨source, _, projected, bounded.1, bounded.2, unbounded⟩

end Mpst.Connection.Splice
