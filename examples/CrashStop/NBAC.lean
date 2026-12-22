/- (*# CrashStop #*) -/
import Mpst.CrashStop.Async
import Mpst.Process.Characteristic

namespace Example.CrashStop.NBAC
open Mpst Mpst.CrashStop.Async Mpst.CrashStop.Async.Protocol

inductive Msg where
  | req | accept | reject | enact | abort | promote | retry
  deriving DecidableEq, Repr

abbrev Role := Fin 4
abbrev G := Global 4 Msg Unit 1
abbrev Ch := Scoped.Channel Role
abbrev c : Role := 0
abbrev leader : Role := 1
abbrev m1 : Role := 2
abbrev m2 : Role := 3

def reliable (r : Role) := r != leader
abbrev R (r : Role) := reliable r = true

def cl : Ch := ⟨c,leader,by decide⟩
def ca : Ch := ⟨c,m1,by decide⟩
def cb : Ch := ⟨c,m2,by decide⟩
def al : Ch := ⟨m1,leader,by decide⟩
def bl : Ch := ⟨m2,leader,by decide⟩
def lc : Ch := ⟨leader,c,by decide⟩
def ba : Ch := ⟨m2,m1,by decide⟩
def ac : Ch := ⟨m1,c,by decide⟩

def tell (ch : Ch) (l : Msg) (g : G) : G := .branch ch (some l) [] g .nil

def broadcast (l : Msg) (g : G) : G := tell cl l (tell ca l (tell cb l g))

/-- G3, G4 and G5. The surviving manager repeats its original vote.
    The promoted leader accepts exactly when both managers voted yes. -/
def recovery (first second : Bool) : G :=
  tell ca .promote (tell cb .retry (tell ba (if second then .accept else .reject)
    (tell ac (if first && second then .accept else .reject)
      (let outcome := if first && second then Msg.enact else Msg.abort
       tell ca outcome (tell cb outcome .end)))))

def decision (first second : Bool) : G :=
  let failure := Scoped.Branches.cons none [] (recovery first second) .nil
  let refused := broadcast .abort (.var 0)
  if first && second then
    .branch lc (some .accept) [] (broadcast .enact (.var 0)) (.cons (some .reject) [] refused failure)
  else .branch lc (some .reject) [] refused failure

def vote (ch : Ch) (next : Bool → G) : G :=
  .branch ch (some .accept) [] (next true) (.cons (some .reject) [] (next false) .nil)

/-- LMCS Figure 10. Broadcast expands in the listed order. -/
def protocol : Global 4 Msg Unit 0 :=
  .mu (broadcast .req (vote al (fun first => vote bl (decision first))))

theorem checked : Committed.Checked reliable protocol := by
  refine ⟨?_,?_,?_,?_⟩ <;> native_decide

abbrev initial := Committed.initialConfig reliable protocol

theorem guarantees : Safe R initial ∧ DeadlockFree R initial ∧ Live R initial :=
  checked.by_projection

/- Check all four local types independently of the projector. Full merge
   reifies a binder per communication node. The leader uses plain projection. -/
abbrev Tree := (d : Nat) → Scoped.Local Role (Option Msg) Unit (d+1)
def done : Tree := fun _ => .end
def again : Tree := fun d => .var (Fin.last d)
def bindNode (a : Tree) : Tree := fun d => .mu (a (d+1))

def menu (dir : Direction) (peer : Role) (l : Msg) (a : Tree)
    (rest : List (Option Msg × Tree) := []) : Tree := fun d =>
  .branch (dir,peer) (some l) [] (a d)
    (rest.foldr (fun (k,b) tail => .cons k [] (b d) tail) .nil)

def output (r : Role) (l : Msg) (a : Tree) := bindNode (menu .send r l a)
def input (r : Role) (l : Msg) (a : Tree) := bindNode (menu .receive r l a)

def coordinatorType : Local 4 Msg Unit :=
  let finalMsg := fun l => output m1 l (output m2 l done)
  let retry := output m1 .promote (output m2 .retry
    (bindNode (menu .receive m1 .accept (finalMsg .enact) [(some .reject,finalMsg .abort)])))
  let repeatMsg := fun l => output leader l (output m1 l (output m2 l again))
  let decision := bindNode (menu .receive leader .accept (repeatMsg .enact)
    [(some .reject,repeatMsg .abort),(none,retry)])
  .mu (menu .send leader .req (output m1 .req (output m2 .req decision)) [] 0)

def leaderType : Local 4 Msg Unit :=
  let refuse := menu .receive c .abort again
  let voteNo := menu .send c .reject refuse
  let voteEither := menu .send c .accept (menu .receive c .enact again) [(some .reject,refuse)]
  let second := fun t => menu .receive m2 .accept t [(some .reject,voteNo)]
  .mu (menu .receive c .req (menu .receive m1 .accept (second voteEither)
    [(some .reject,second voteNo)]) [] 0)

def firstType : Local 4 Msg Unit :=
  let reject := output c .reject (input c .abort done)
  let accept := output c .accept (input c .enact done)
  let promoted := fun t => bindNode (menu .receive m2 .accept t [(some .reject,reject)])
  -- After a decision the reified graph reads req and returns to the vote node.
  let restart := input c .req (fun d => .var ⟨d-1,by omega⟩)
  let yes := bindNode (menu .receive c .enact restart
    [(some .abort,restart),(some .promote,promoted accept)])
  -- Figure 11 also prints enact here. Neither global continuation
  -- following m1's rejection in Figure 10 allows enact.
  let no := bindNode (menu .receive c .abort restart [(some .promote,promoted reject)])
  .mu (menu .receive c .req (bindNode (menu .send leader .accept yes [(some .reject,no)])) [] 0)

def secondType : Local 4 Msg Unit :=
  let yes := bindNode (menu .receive c .enact again [(some .abort,again),
    (some .retry,output m1 .accept (bindNode (menu .receive c .enact done [(some .abort,done)])))])
  let no := bindNode (menu .receive c .abort again [(some .retry,output m1 .reject (input c .abort done))])
  .mu (menu .receive c .req (bindNode (menu .send leader .accept yes [(some .reject,no)])) [] 0)

theorem projections :
    project reliable c protocol = some coordinatorType ∧
    project reliable leader protocol = some leaderType ∧
    project reliable m1 protocol = some firstType ∧
    project reliable m2 protocol = some secondType := by
  refine ⟨?_,?_,?_,?_⟩ <;> native_decide

/-- The characteristic processes take the first output (in particular
    m1 accepts, as in Figure 12) and implement all input alternatives. -/
abbrev V (_ : Unit) := Unit
def network : Network 4 Msg V :=
  ⟨fun r => (initial.endpoint r).map (Process.characteristic (Value := V) (fun _ => ())),
    fun _ => some []⟩

theorem typed : network.Typed initial := by
  refine ⟨?_,fun _ => rfl⟩
  intro r
  simp only [network]
  cases initial.endpoint r with
  | none => exact .none
  | some t => exact .some (Process.characteristic_typed _ t)

theorem sessionLive : Network.SessionLive R network :=
  checked.session_liveness typed

abbrev Trace := List (Action 4 Msg Unit)
abbrev State := Config 4 Msg Unit

def exchange (d : Ch) (l : Msg) : Trace :=
  [.send (channel d) (l,[]), .recv (channel d) (l,[])]

def requests := exchange cl .req ++ exchange ca .req ++ exchange cb .req
def ballot (b : Bool) : Msg := if b then .accept else .reject
def outcome (b : Bool) : Msg := if b then .enact else .abort
def votes (a b : Bool) := exchange al (ballot a) ++ exchange bl (ballot b)
def notify (l : Msg) := exchange ca l ++ exchange cb l

def round (a b approve : Bool) : Trace :=
  let yes := a && b && approve
  requests ++ votes a b ++ exchange lc (ballot yes) ++
    exchange cl (outcome yes) ++ notify (outcome yes)

def failover (a b : Bool) : Trace :=
  [.detect (channel lc)] ++ exchange ca .promote ++ exchange cb .retry ++
    exchange ba (ballot b) ++ exchange ac (ballot (a && b)) ++ notify (outcome (a && b))

def lateFailure (a b : Bool) := requests ++ votes a b ++ [.crash leader] ++ failover a b

/-- Requests and votes addressed to the failed leader are lost. -/
def leaderDown (a b : Bool) : Trace :=
  [.send (channel cl) (.req,[])] ++ exchange ca .req ++ exchange cb .req ++
    [.send (channel al) (ballot a,[]), .send (channel bl) (ballot b,[])] ++ failover a b

def earlyFailure (a b : Bool) : Trace := .crash leader :: leaderDown a b

def drained (s : State) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    if ne : i ≠ j then
      s.queue ⟨i,j,ne⟩ == (if j = leader then none else some [])
    else true

def recovered (s : State) : Bool :=
  drained s && (List.finRange 4).all fun r =>
    s.endpoint r == (if r = leader then none else some .end)

def passes (trace : Trace) (test : State → Bool) : Bool :=
  (Replay.run reliable 2 initial trace).any fun result => test result.val

theorem witnessed {trace : Trace} {test : State → Bool} (ok : passes trace test) :
    ∃ s, Run (Step R) trace initial s ∧ test s := by
  unfold passes at ok
  cases eq : Replay.run reliable 2 initial trace with
  | none => simp [eq] at ok
  | some result => rw [eq] at ok; exact ⟨_,result.property,ok⟩

theorem recovery_runs (a b : Bool) :
    (∃ s, Run (Step R) (earlyFailure a b) initial s ∧ recovered s) ∧
    (∃ s, Run (Step R) (lateFailure a b) initial s ∧ recovered s) := by
  constructor <;> apply witnessed <;> cases a <;> cases b <;> native_decide

/-- A normal round recurs. Exercise all vote pairs and the leader's
    discretionary rejection before another round with failover. -/
theorem recursive_run (a b approve : Bool) :
    ∃ s, Run (Step R) (round a b approve ++ lateFailure true true) initial s ∧ recovered s := by
  apply witnessed
  cases a <;> cases b <;> cases approve <;> native_decide

/-- The leader sends its answer just before crashing. Detection cannot
    overtake the queued answer. -/
def inFlight : Trace :=
  requests ++ votes true true ++ [.send (channel lc) (.accept,[]), .crash leader]

theorem buffered_crash :
    ∃ s, Run (Step R) inFlight initial s ∧ s.endpoint leader = none ∧
      s.queue (channel lc) = some [(.accept,[])] ∧ ¬ Enabled R s (.detect (channel lc)) := by
  have ok : passes inFlight (fun s => s.endpoint leader == none &&
      s.queue (channel lc) == some [(.accept,[])]) := by native_decide
  obtain ⟨s,path,post⟩ := witnessed ok
  simp only [Bool.and_eq_true,beq_iff_eq] at post
  exact ⟨s,path,post.1,post.2,fun ⟨_,step⟩ => Step.no_early_detection post.2 step⟩

theorem drain_and_resume :
    ∃ s, Run (Step R) (inFlight ++ [.recv (channel lc) (.accept,[]),
      .send (channel cl) (.enact,[])] ++ notify .enact ++ leaderDown true false)
      initial s ∧ recovered s := by
  apply witnessed
  native_decide

/-- Every replay, including the crash scenarios above, has a matching
    global execution with the same events. -/
theorem global_run {trace : Trace} {s : State} (path : Run (Step R) trace initial s) :
    ∃ f h, Run (Committed.transition R) trace
      (fun _ => false,Scoped.Async.initial protocol) (f,h) ∧ Committed.Associated f h s ∧
      Committed.Corresponds R f h s :=
  Committed.correspondence_run (Committed.initial_shape checked.handlers)
    (Committed.valid_initial.mpr ⟨checked.guarded,checked.distinct⟩) checked.exact.associated path

end Example.CrashStop.NBAC
