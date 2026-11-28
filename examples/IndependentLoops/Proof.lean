import Mpst

namespace IndependentLoops

open Mpst Mpst.Scoped
open Mpst.Scoped.Async

-- A, B, C and D are numbered 0, 1, 2 and 3.
def foo : Communication (Fin 4) String Unit := ⟨0, 1, by decide, "Foo", []⟩
def bar : Communication (Fin 4) String Unit := ⟨2, 3, by decide, "Bar", []⟩

def protocol : Scoped.Global (Fin 4) String Unit 0 :=
  .mu (Scoped.Global.message foo (Scoped.Global.message bar (.var 0)))

inductive Action where
  | sendFoo | receiveFoo | sendBar | receiveBar

def Action.event : Action → Async.Event (Fin 4) String Unit
  | .sendFoo => ⟨.send, foo⟩
  | .receiveFoo => ⟨.receive, foo⟩
  | .sendBar => ⟨.send, bar⟩
  | .receiveBar => ⟨.receive, bar⟩

/-- C and D can complete a round through the still-ready Foo prefix.
The residual keeps that Foo and returns to the loop underneath it. -/
theorem bar_before_foo :
    Run Step [Action.sendBar.event, Action.receiveBar.event] (initial protocol)
      (initial (Scoped.Global.message foo protocol)) :=
  .cons (.unfold (.underReady (by decide) (by decide) .sendHead .nil))
    (.cons (.underReady (by decide) (by decide) .receiveHead .nil) .empty)

private def endpoints : Endpoints 4 String Unit := fun role =>
  if role = 0 then .mu (.branch (.send, 1) "Foo" [] (.var 0) .nil)
  else if role = 1 then .mu (.branch (.receive, 0) "Foo" [] (.var 0) .nil)
  else if role = 2 then .mu (.branch (.send, 3) "Bar" [] (.var 0) .nil)
  else .mu (.branch (.receive, 2) "Bar" [] (.var 0) .nil)

private theorem projected (role : Fin 4) :
    Scoped.Global.project role protocol = some (endpoints role) := by
  have bound := role.isLt
  have values : role.val = 0 ∨ role.val = 1 ∨ role.val = 2 ∨ role.val = 3 := by omega
  have roles : role = 0 ∨ role = 1 ∨ role = 2 ∨ role = 3 :=
    values.imp Fin.ext (fun rest => rest.imp Fin.ext (fun last => last.imp Fin.ext Fin.ext))
  rcases roles with rfl | rfl | rfl | rfl <;> rfl

structure Pending where
  foo : Nat
  bar : Nat

/-- Each channel has its own count of in-flight messages. A receive requires
a positive count on its channel. -/
inductive BalanceStep : Action → Pending → Pending → Prop where
  | sendFoo {foo bar : Nat} : BalanceStep .sendFoo ⟨foo, bar⟩ ⟨foo + 1, bar⟩
  | receiveFoo {foo bar : Nat} : BalanceStep .receiveFoo ⟨foo + 1, bar⟩ ⟨foo, bar⟩
  | sendBar {foo bar : Nat} : BalanceStep .sendBar ⟨foo, bar⟩ ⟨foo, bar + 1⟩
  | receiveBar {foo bar : Nat} : BalanceStep .receiveBar ⟨foo, bar + 1⟩ ⟨foo, bar⟩

private def fooChannel : Cfsm.Channel 4 := ⟨foo.sender, foo.receiver, foo.distinct⟩
private def barChannel : Cfsm.Channel 4 := ⟨bar.sender, bar.receiver, bar.distinct⟩

private def fooMessage : String × List Unit := (foo.label, foo.payloads)
private def barMessage : String × List Unit := (bar.label, bar.payloads)

private theorem distinctChannels : fooChannel ≠ barChannel := by decide

private def queues (pending : Pending) : Cfsm.Queues 4 (String × List Unit) := fun channel =>
  if channel = fooChannel then List.replicate pending.foo fooMessage
  else if channel = barChannel then List.replicate pending.bar barMessage
  else []

private theorem queues_foo (pending : Pending) :
    queues pending fooChannel = List.replicate pending.foo fooMessage := by simp [queues]

private theorem queues_bar (pending : Pending) :
    queues pending barChannel = List.replicate pending.bar barMessage := by
  simp [queues, Ne.symm distinctChannels]

private theorem idle_foo {before after : Pending} {channel : Cfsm.Channel 4}
    (unchanged : after.bar = before.bar) (other : channel ≠ fooChannel) :
    queues after channel = queues before channel := by simp [queues, other, unchanged]

private theorem idle_bar {before after : Pending} {channel : Cfsm.Channel 4}
    (unchanged : after.foo = before.foo) (other : channel ≠ barChannel) :
    queues after channel = queues before channel := by simp [queues, other, unchanged]

private theorem balance_queue_step {action : Action} {before after : Pending}
    (step : BalanceStep action before after) :
    Cfsm.QueueStep action.event.toCfsm (queues before) (queues after) := by
  cases step with
  | @sendFoo foo bar =>
    refine ⟨?_, fun _ other => idle_foo rfl other⟩
    change queues ⟨foo + 1, bar⟩ fooChannel = queues ⟨foo, bar⟩ fooChannel ++ [fooMessage]
    simp only [queues_foo, List.replicate_succ']
  | @receiveFoo foo bar =>
    refine ⟨?_, fun _ other => idle_foo rfl other⟩
    change queues ⟨foo + 1, bar⟩ fooChannel = fooMessage :: queues ⟨foo, bar⟩ fooChannel
    simp only [queues_foo, List.replicate_succ]
  | @sendBar foo bar =>
    refine ⟨?_, fun _ other => idle_bar rfl other⟩
    change queues ⟨foo, bar + 1⟩ barChannel = queues ⟨foo, bar⟩ barChannel ++ [barMessage]
    simp only [queues_bar, List.replicate_succ']
  | @receiveBar foo bar =>
    refine ⟨?_, fun _ other => idle_bar rfl other⟩
    change queues ⟨foo, bar + 1⟩ barChannel = barMessage :: queues ⟨foo, bar⟩ barChannel
    simp only [queues_bar, List.replicate_succ]

private theorem queue_balance_step {action : Action} {before : Pending}
    {after : Cfsm.Queues 4 (String × List Unit)}
    (step : Cfsm.QueueStep action.event.toCfsm (queues before) after) :
    ∃ next, BalanceStep action before next ∧ after = queues next := by
  have possible : ∃ next, BalanceStep action before next := by
    rcases before with ⟨foo, bar⟩
    cases action with
    | sendFoo => exact ⟨_, .sendFoo⟩
    | sendBar => exact ⟨_, .sendBar⟩
    | receiveFoo =>
      cases foo with
      | zero =>
        have queued := step.1
        change queues ⟨0, bar⟩ fooChannel = fooMessage :: _ at queued
        rw [queues_foo] at queued
        cases queued
      | succ foo => exact ⟨_, .receiveFoo⟩
    | receiveBar =>
      cases bar with
      | zero =>
        have queued := step.1
        change queues ⟨foo, 0⟩ barChannel = barMessage :: _ at queued
        rw [queues_bar] at queued
        cases queued
      | succ bar => exact ⟨_, .receiveBar⟩
  obtain ⟨next, allowed⟩ := possible
  exact ⟨next, allowed, step.unique (balance_queue_step allowed)⟩

private def config (pending : Pending) : Configuration 4 String Unit := ⟨endpoints, queues pending⟩

private theorem config_empty : config ⟨0, 0⟩ = Configuration.initial endpoints := by
  have empty : queues ⟨0, 0⟩ = Cfsm.emptyQueues := by
    funext channel
    simp [queues, Cfsm.emptyQueues]
  exact congrArg (Configuration.mk endpoints) empty

private theorem balance_step_to_local {action : Action} {before after : Pending}
    (step : BalanceStep action before after) :
    Configuration.step action.event.toCfsm (config before) (config after) := by
  refine ⟨?_, fun _ _ => rfl, balance_queue_step step⟩
  cases action <;> exact .unfold .selectHead

private theorem balance_run_to_local {actions : List Action} {before after : Pending}
    (run : Run BalanceStep actions before after) :
    Run Configuration.step ((actions.map Action.event).map Async.Event.toCfsm) (config before) (config after) := by
  induction run with
  | empty => exact .empty
  | cons step _ ih => exact .cons (balance_step_to_local step) ih

private theorem local_run_to_balance (actions : List Action) {pending : Pending}
    {before after : Configuration 4 String Unit}
    (fromQueues : before.queues = queues pending)
    (run : Run Configuration.step ((actions.map Action.event).map Async.Event.toCfsm) before after) :
    ∃ next, Run BalanceStep actions pending next := by
  induction actions generalizing pending before with
  | nil => exact ⟨_, .empty⟩
  | cons action rest ih =>
    cases run with
    | cons first remaining =>
      obtain ⟨_, step, queuesAfter⟩ := queue_balance_step (fromQueues ▸ first.2.2)
      obtain ⟨_, balance⟩ := ih queuesAfter remaining
      exact ⟨_, .cons step balance⟩

/-- Every interleaving is possible exactly when it respects the independent
FIFO balances of Foo and Bar. There is no bound on how far either pair can
run ahead of the other. -/
theorem traces_iff_balance (actions : List Action) :
    Traces protocol (actions.map Action.event) ↔ ∃ next, Run BalanceStep actions ⟨0, 0⟩ next := by
  have initialProjection : ProjectsConfiguration (initial protocol) (Configuration.initial endpoints) :=
    ⟨fun role => Scoped.Global.project_async (projected role), initial_projects_queues protocol⟩
  rw [Traces, global_local_traces_iff initialProjection]
  constructor
  · rintro ⟨_, run⟩
    exact local_run_to_balance actions (congrArg Configuration.queues config_empty.symm) run
  · rintro ⟨_, run⟩
    exact ⟨_, config_empty ▸ balance_run_to_local run⟩

private theorem repeat_round {send receive : Action}
    (round : Run BalanceStep [send, receive] ⟨0, 0⟩ ⟨0, 0⟩) (n : Nat) :
    Run BalanceStep (List.replicate n [send, receive]).flatten ⟨0, 0⟩ ⟨0, 0⟩ := by
  induction n with
  | zero => exact .empty
  | succ _ ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact round.append ih

/-- Either pair can finish any finite number of rounds while the other pair
takes no steps at all. -/
theorem either_pair_alone (n : Nat) :
    Traces protocol ((List.replicate n [Action.sendFoo, .receiveFoo]).flatten.map Action.event) ∧
    Traces protocol ((List.replicate n [Action.sendBar, .receiveBar]).flatten.map Action.event) :=
  ⟨(traces_iff_balance _).mpr ⟨_, repeat_round (.cons .sendFoo (.cons .receiveFoo .empty)) n⟩,
   (traces_iff_balance _).mpr ⟨_, repeat_round (.cons .sendBar (.cons .receiveBar .empty)) n⟩⟩

end IndependentLoops
