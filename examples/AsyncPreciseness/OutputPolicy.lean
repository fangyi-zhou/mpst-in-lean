import Mpst.Process.BoundedOutputPruning

namespace Mpst.Examples.AsyncPreciseness

open Process
open Scoped (Branches Local)
open Scoped.Local.Async (Action FollowTrace Follows Path Prunes Tree exists_pruning_of_local_run)

private abbrev Value (_ : Unit) := Unit
private abbrev P := Proc (Fin 3) String Value
local notation "LType" => Scoped.Local (Fin 3) String Unit
private abbrev Msg := Message String Value
private abbrev Event := Action (Fin 3) String Unit

private def sendMenu (first second : LType depth) : LType depth :=
  .branch (.send, 1) "Ping" [] first (.cons "Stop" [] second .nil)

private def senderBody : LType 1 := sendMenu (.var 0) (.var 0)
private def loopingSender : LType 0 := .mu senderBody

private def PreservesSendSteps (source target : P 0) : Prop :=
  ∀ {peer message after}, Step peer message .send target after → Step peer message .send source after

private theorem variable_steps {replacement : P 0} :
    ∀ {program : P 1}, Typed program (.var 0 : LType 1) →
      PreservesSendSteps (program.substitute (Fin.cases replacement Proc.var)) replacement
  | _, .var => id
  | _, .cond (test := true) yes _ => fun step => .condTrue (variable_steps yes step)
  | _, .cond (test := false) _ no => fun step => .condFalse (variable_steps no step)

private theorem next_at_menu {first second : LType depth} {next : LType depth} {msg : Msg}
    (selected : Branches.Selects msg.label msg.sorts next (.cons "Ping" [] first (.cons "Stop" [] second .nil))) :
    next = first ∨ next = second := by
  obtain ⟨label, sorts, payload⟩ := msg
  cases selected with
  | here => exact .inl rfl
  | there later => cases later with
    | here => exact .inr rfl
    | there impossible => cases impossible

private theorem body_steps (replacement : P 0) :
    ∀ {program : P 1}, Typed program senderBody →
      ∃ (message : Msg) (after : P 0),
        Step 1 message .send (program.substitute (Fin.cases replacement Proc.var)) after ∧ PreservesSendSteps after replacement
  | _, .send selected next => by
    obtain rfl | rfl := next_at_menu selected
    all_goals exact ⟨_, _, .send, variable_steps next⟩
  | _, .cond (test := true) yes _ => by
    obtain ⟨msg, after, first, returns⟩ := body_steps replacement yes
    exact ⟨msg, after, .condTrue first, returns⟩
  | _, .cond (test := false) _ no => by
    obtain ⟨msg, after, first, returns⟩ := body_steps replacement no
    exact ⟨msg, after, .condFalse first, returns⟩

private inductive EventuallyRepeatsSend : P 0 → Prop where
  | steady : Step 1 msg .send program after → Step 1 msg .send after after → EventuallyRepeatsSend program
  | advance : Step 1 msg .send program after → EventuallyRepeatsSend after → EventuallyRepeatsSend program

private theorem EventuallyRepeatsSend.lift {program lifted : P 0} (stable : EventuallyRepeatsSend program) (same : PreservesSendSteps lifted program) :
    EventuallyRepeatsSend lifted := by
  cases stable with
  | steady first repeats => exact .steady (same first) repeats
  | advance first rest => exact .advance (same first) rest

mutual
  private theorem settles_loop : ∀ {program : P 0}, Typed program loopingSender → EventuallyRepeatsSend program
    | _, .mu (body := programBody) body => by
      obtain ⟨msg, after, first, returns⟩ := body_steps (.mu programBody) body
      have moves : Step 1 msg .send (.mu programBody) after := .unfold first
      exact .steady moves (returns moves)
    | _, .roll body => (settles_menu body).lift (fun move => .roll move)
    | _, .cond (test := true) yes _ => (settles_loop yes).lift (fun move => .condTrue move)
    | _, .cond (test := false) _ no => (settles_loop no).lift (fun move => .condFalse move)

  private theorem settles_menu : ∀ {program : P 0}, Typed program (sendMenu loopingSender loopingSender) → EventuallyRepeatsSend program
    | _, .send selected next => by
      obtain rfl | rfl := next_at_menu selected
      all_goals exact .advance .send (settles_loop next)
    | _, .cond (test := true) yes _ => (settles_menu yes).lift (fun move => .condTrue move)
    | _, .cond (test := false) _ no => (settles_menu no).lift (fun move => .condFalse move)
end

private def sent (message : Msg) : Event := ⟨.send, 1, message.label, message.sorts⟩

private theorem send_path_head {program after : P 0} {message : Msg} {path : Path Event}
    (move : Step 1 message .send program after) (runs : ExecutesPath program path) :
    path.atIndex 0 = some (sent message) ∧ ExecutesPath after path.tail := by
  rcases (ExecutesPath.eq_1 _ _).mp runs with ⟨_, ended⟩ | ⟨⟨direction, peer, actual⟩, next, head, first, tail⟩
  · cases ended.step_iff.mp move
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := move.send_deterministic rfl first
    exact ⟨head, tail⟩

private theorem repeat_send {program : P 0} {message : Msg} {path : Path Event}
    (repeats : Step 1 message .send program program) (runs : ExecutesPath program path) (index : Nat) :
    path.atIndex index = some (sent message) := by
  induction index generalizing path with
  | zero => exact (send_path_head repeats runs).1
  | succ index ih => exact ih (send_path_head repeats runs).2

private theorem EventuallyRepeatsSend.eventually_constant {program : P 0} {path : Path Event}
    (settled : EventuallyRepeatsSend program) (runs : ExecutesPath program path) :
    ∃ start event, ∀ index ≥ start, path.atIndex index = some event := by
  induction settled generalizing path with
  | @steady msg _ _ first repeats =>
    obtain ⟨head, tail⟩ := send_path_head first runs
    refine ⟨0, sent msg, fun index _ => ?_⟩
    cases index with
    | zero => exact head
    | succ index => exact repeat_send repeats tail index
  | advance first _ ih =>
    obtain ⟨start, event, later⟩ := ih (send_path_head first runs).2
    refine ⟨start + 1, event, fun index reached => ?_⟩
    cases index with
    | zero => omega
    | succ index => exact later index (Nat.le_of_succ_le_succ reached)

private def nextOutput (index : Nat) : Event :=
  ⟨.send, 1, if index % 2 = 0 then "Ping" else "Stop", []⟩

private def alternating (index : Nat) : Option (Event × Nat) :=
  some (nextOutput index, index + 1)

-- The finite run exercises both branches of the binder.
example : ∃ tree residual, Prunes .send Local.observes loopingSender tree ∧
    FollowTrace Tree.observes [nextOutput 0, nextOutput 1] tree residual := by
  have run : Run (fun (event : Event) => Local.Step event.direction event.peer event.label event.sorts)
      [nextOutput 0, nextOutput 1] loopingSender loopingSender :=
    .cons (.unfold .selectHead) (.cons (.unfold (.selectTail .here)) .empty)
  exact exists_pruning_of_local_run (by decide) (by decide) run

private theorem alternating_at (start index : Nat) :
    (Path.unfold alternating start).atIndex index = some (nextOutput (start + index)) := by
  induction index generalizing start with
  | zero => rfl
  | succ index ih =>
    change (Path.unfold alternating start).tail.atIndex index = _
    rw [Path.unfold_tail (show alternating start = some (nextOutput start, start + 1) from rfl), ih]
    congr 2
    omega

/-- No program with this syntax-directed recursive type can execute the
entire alternating path. -/
theorem alternating_output_has_no_typed_execution {program : P 0}
    (typed : Typed program loopingSender) : ¬ ExecutesPath program (Path.unfold alternating 0) := by
  intro executes
  obtain ⟨start, event, later⟩ := (settles_loop typed).eventually_constant executes
  have even := later (2 * start) (by omega)
  have odd := later (2 * start + 1) (by omega)
  rw [alternating_at, Nat.zero_add] at even odd
  have same := congrArg Action.label (Option.some.inj (even.trans odd.symm))
  simp [nextOutput, show 2 * start % 2 = 0 by omega] at same

private def alternatingGraph : Local.Graph (Fin 3) String Unit where
  State := Bool
  states := [true, false]
  allStates := fun state => by cases state <;> simp
  stateEq := inferInstance
  start := true
  head state := .choice .send 1 ⟨if state then "Ping" else "Stop", [], !state⟩ []

/-- A two-state single-output pruning of the same recursive type has the
alternating path. -/
theorem alternating_output_prunes :
    alternatingGraph.WellFormed ∧
    Prunes .send Local.observes loopingSender (Tree.ofHeads alternatingGraph.head alternatingGraph.start) ∧
    Follows Tree.observes (Tree.ofHeads alternatingGraph.head alternatingGraph.start) (Path.unfold alternating 0) := by
  refine ⟨fun state => by cases state <;> decide, ?_, ?_⟩
  · let related (source : LType 0) tree :=
      source = loopingSender ∧ ∃ state, tree = Tree.ofHeads alternatingGraph.head state
    apply Prunes.coinduct .send Local.observes related ?_ _ _
      ⟨rfl, alternatingGraph.start, rfl⟩
    rintro _ _ ⟨rfl, state, rfl⟩
    refine ⟨_, ⟨_, .unfold .branch, rfl⟩, ?_⟩
    rw [Tree.head_ofHeads]
    cases state <;> apply Scoped.Local.Async.Pruning.Rule.select
    · intro alt member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, true, rfl⟩
    · intro alt member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, false, rfl⟩
  · let state (index : Nat) : alternatingGraph.State := decide (index % 2 = 0)
    have advance : ∀ index, match alternating index with
      | none => alternatingGraph.observe (state index) .end
      | some (action, next) =>
        Local.ObservedStep alternatingGraph.observe action.direction action.peer action.label action.sorts
          (state index) (state next) := by
      intro index
      apply alternatingGraph.observed_step.mpr
      by_cases parity : index % 2 = 0
      · have next : (index + 1) % 2 ≠ 0 := by omega
        simp only [nextOutput, state, decide_eq_true parity, decide_eq_false next,
          ite_eq_left parity, alternatingGraph]
        exact .choose List.mem_cons_self
      · have next : (index + 1) % 2 = 0 := by omega
        simp only [nextOutput, state, decide_eq_true next, decide_eq_false parity,
          ite_eq_right parity, alternatingGraph]
        exact .choose List.mem_cons_self
    exact (Follows.of_unfold alternating state advance 0).of_bisimilar alternatingGraph.observe_functional
      (Scoped.Local.Async.graph_bisimilar_unfolding alternatingGraph _)

/-- Every finite prefix of the alternating pruning admits a typed implementation. -/
theorem alternating_output_follows_bounded (depth : Nat) :
    ∃ program : P 0, Typed program loopingSender ∧
      FollowsPruning depth program (Tree.ofHeads alternatingGraph.head alternatingGraph.start) :=
  exists_typed_following_pruning (fun _ => ()) alternating_output_prunes.2.1 depth

end Mpst.Examples.AsyncPreciseness
