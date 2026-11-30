import Mpst.Scoped.AsyncPeerExtension

namespace Mpst.Scoped.Async

open _root_.Mpst.Scoped.Local (Head)
open Local.Async (Action Prunes Tree)
open Local.Async.Pruning

variable {n : Nat} {Label SortName : Type}

local notation "L" => Endpoint n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "History" => (L × List Act)
local notation "LocalHead" => Head (Fin n) Label SortName L
local notation "HistoryHead" => Head (Fin n) Label SortName History

private abbrev Waiting : Types → Cfsm.Channel n → Prop :=
  fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender

private def Received (before : Types) (paths : Fin n → Local.Async.Path Act) (hole peer : Fin n)
    (history : List Act) (message : Label × List SortName) : Prop :=
  ∃ (run : Exec) (time : Nat) (channel : Cfsm.Channel n),
    run.states 0 = before ∧ run.Fair ∧ run.Live Configuration.queues Waiting ∧ UsesPeerOutputs paths run hole ∧
    channel.sender = peer ∧ channel.receiver = hole ∧ endpointTrace hole (run.traceBefore time) = history ∧
    run.events time = some ⟨.receive, channel, message⟩

private theorem Received.unique {before : Types} {paths : Fin n → Local.Async.Path Act} {hole peer : Fin n}
    {history : List Act} {first second : Label × List SortName}
    (valid : ∀ role, role ≠ hole → Local.Unambiguous (before.endpoints role))
    (left : Received before paths hole peer history first) (right : Received before paths hole peer history second) :
    first = second := by
  obtain ⟨run, time, channel, starts, _, _, uses, sender, receiver, trace, fires⟩ := left
  obtain ⟨reference, later, other, begins, fair, live, copies, otherSender, otherReceiver, same, emitted⟩ := right
  have sameChannel : other = channel := by
    cases channel
    cases other
    congr 1
    · exact otherSender.trans sender.symm
    · exact otherReceiver.trans receiver.symm
  subst other
  exact receive_at_same_history_of_common_peer_outputs fair live uses copies (begins.trans starts.symm)
    (begins.symm ▸ valid) receiver (trace.trans same.symm) fires emitted

private def withHistory (direction : Direction) (peer : Fin n) (history : List Act)
    (alt : Local.Alternative Label SortName L) : Local.Alternative Label SortName History :=
  alt.map fun next => (next, history ++ [⟨direction, peer, alt.label, alt.sorts⟩])

private noncomputable def inputBranch (before : Types) (paths : Fin n → Local.Async.Path Act) (hole peer : Fin n)
    (history : List Act) (first : Local.Alternative Label SortName L) (rest : List (Local.Alternative Label SortName L)) :
    Local.Alternative Label SortName L := by
  classical
  exact if available : ∃ alt ∈ first :: rest, Received before paths hole peer history (alt.label, alt.sorts)
    then available.choose else first

private theorem inputBranch_mem (before : Types) (paths : Fin n → Local.Async.Path Act) (hole peer : Fin n)
    (history : List Act) (first : Local.Alternative Label SortName L) (rest : List (Local.Alternative Label SortName L)) :
    inputBranch before paths hole peer history first rest ∈ first :: rest := by
  classical
  unfold inputBranch
  split
  next available => exact available.choose_spec.1
  next => exact List.mem_cons_self

private theorem inputBranch_received {before : Types} {paths : Fin n → Local.Async.Path Act} {hole peer : Fin n}
    {history : List Act} {first : Local.Alternative Label SortName L} {rest : List (Local.Alternative Label SortName L)}
    {alt : Local.Alternative Label SortName L}
    (member : alt ∈ first :: rest) (received : Received before paths hole peer history (alt.label, alt.sorts)) :
    let selected := inputBranch before paths hole peer history first rest
    Received before paths hole peer history (selected.label, selected.sorts) := by
  classical
  have available : ∃ alt ∈ first :: rest, Received before paths hole peer history (alt.label, alt.sorts) :=
    ⟨alt, member, received⟩
  dsimp
  unfold inputBranch
  rw [dite_eq_left available]
  exact available.choose_spec.2

private noncomputable def pruneHead (before : Types) (paths : Fin n → Local.Async.Path Act) (hole : Fin n)
    (history : List Act) : LocalHead → HistoryHead
  | .end => .end
  | .choice .receive peer first rest =>
    .choice .receive peer (withHistory .receive peer history (inputBranch before paths hole peer history first rest)) []
  | .choice .send peer first rest =>
    .choice .send peer (withHistory .send peer history first) (rest.map (withHistory .send peer history))

private theorem pruneHead_rule {invariant : L → Prop} (before : Types)
    (paths : Fin n → Local.Async.Path Act) (hole : Fin n) (history : List Act)
    (head : LocalHead) (guarded : ∀ alt ∈ head.alternatives, invariant alt.next) :
    Rule .receive (fun (a : L) (b : History) => a = b.1 ∧ invariant a)
      head (pruneHead before paths hole history head) := by
  cases head with
  | «end» => exact .end
  | choice direction peer first rest =>
    cases direction with
    | receive =>
      let chosen := inputBranch before paths hole peer history first rest
      have member := inputBranch_mem before paths hole peer history first rest
      apply Rule.select
      intro target present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨chosen, member, rfl, rfl, rfl, guarded _ member⟩
    | send =>
      apply Rule.retain (by decide)
      exact Menu.map_children
        (fun alt => (withHistory .send peer history alt).next) _ (fun alt member => ⟨rfl, guarded alt member⟩)

private noncomputable def historyHeads (before : Types) (paths : Fin n → Local.Async.Path Act)
    (hole : Fin n) (state : History) : HistoryHead := by
  classical
  exact if exposed : ∃ head : LocalHead, Local.observes state.1 head
    then pruneHead before paths hole state.2 exposed.choose else .end

private theorem historyHeads_of_observes {before : Types} {paths : Fin n → Local.Async.Path Act} {hole : Fin n}
    {state : History} {head : LocalHead} (exposed : Local.observes state.1 head) :
    historyHeads before paths hole state = pruneHead before paths hole state.2 head := by
  classical
  have existsHead : ∃ h : LocalHead, Local.observes state.1 h := ⟨head, exposed⟩
  unfold historyHeads
  rw [dite_eq_left existsHead, Local.observes_functional existsHead.choose_spec exposed]

private theorem observed_inputBranch_eq {before : Types} {paths : Fin n → Local.Async.Path Act}
    {hole peer : Fin n} {state : History} {first : Local.Alternative Label SortName L}
    {rest : List (Local.Alternative Label SortName L)} {alt : Local.Alternative Label SortName L}
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (unambiguous : Local.Unambiguous state.1)
    (exposed : Local.observes state.1 (.choice .receive peer first rest))
    (member : alt ∈ first :: rest)
    (received : Received before paths hole peer state.2 (alt.label, alt.sorts)) :
    inputBranch before paths hole peer state.2 first rest = alt := by
  let chosen := inputBranch before paths hole peer state.2 first rest
  have sigEq : (chosen.label, chosen.sorts) = (alt.label, alt.sorts) :=
    Received.unique (fun role _ => valid role) (inputBranch_received member received) received
  obtain ⟨label, sorts⟩ := Prod.mk.inj sigEq
  have target : Local.Step .receive peer alt.label alt.sorts state.1 alt.next :=
    Local.observes_step_iff.mp ⟨_, exposed, .choose member⟩
  have selected : Local.Step .receive peer chosen.label chosen.sorts state.1 chosen.next :=
    Local.observes_step_iff.mp ⟨_, exposed, .choose (inputBranch_mem before paths hole peer state.2 first rest)⟩
  rw [label, sorts] at selected
  have next := unambiguous.step_unique selected target
  have components : (chosen.label, chosen.sorts, chosen.next) = (alt.label, alt.sorts, alt.next) :=
    Prod.ext label (Prod.ext sorts next)
  exact congrArg (fun signature : Label × List SortName × L =>
    (⟨signature.1, signature.2.1, signature.2.2⟩ : Local.Alternative Label SortName L)) components

private theorem unambiguous_after_run {source target : L} {actions : List Act}
    (initial : Local.Unambiguous source)
    (trace : Run (fun (act : Act) => Local.Step act.direction act.peer act.label act.sorts)
      actions source target) : Local.Unambiguous target := by
  induction trace with
  | empty => exact initial
  | cons step _ ih => exact ih (initial.step step)

private theorem historyHeads_follows_event {before : Types} {paths : Fin n → Local.Async.Path Act}
    {hole : Fin n} {run : Exec} {time : Nat} {event : Fifo}
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (starts : run.states 0 = before) (fair : run.Fair) (live : run.Live Configuration.queues Waiting)
    (uses : UsesPeerOutputs paths run hole) (active : event.subject = hole)
    (fired : run.events time = some event) :
    Head.Step event.direction (peer event) event.message.1 event.message.2
      (historyHeads before paths hole
        ((run.states time).endpoints hole, endpointTrace hole (run.traceBefore time)))
      ((run.states (time + 1)).endpoints hole,
        endpointTrace hole (run.traceBefore time) ++ [endpointAction event]) := by
  obtain ⟨direction, channel, label, sorts⟩ := event
  let history := endpointTrace hole (run.traceBefore time)
  let alt : Local.Alternative Label SortName L := ⟨label, sorts, (run.states (time + 1)).endpoints hole⟩
  cases direction with
  | send =>
    have moved := (Cfsm.Execution.event_step fired).1
    rw [active] at moved
    obtain ⟨head, exposed, step⟩ := Local.observes_step_iff.mpr moved
    rw [historyHeads_of_observes (state := (_, _)) exposed]
    cases step with
    | choose member =>
      apply Head.Step.choose
      change withHistory .send channel.receiver history alt ∈
        ((List.cons _ _).map (withHistory .send channel.receiver history))
      exact List.mem_map_of_mem member
  | receive =>
    have moved := (Cfsm.Execution.event_step fired).1
    rw [active] at moved
    obtain ⟨head, exposed, step⟩ := Local.observes_step_iff.mpr moved
    rw [historyHeads_of_observes (state := (_, _)) exposed]
    cases step with
    | @choose first rest _ =>
      rename_i member
      have received : Received before paths hole channel.sender history (alt.label, alt.sorts) :=
        ⟨run, time, channel, starts, fair, live, uses, rfl, active, rfl, fired⟩
      have stateValid := unambiguous_after_run (starts.symm ▸ valid hole)
        (Configuration.endpoint_run (run.traceBefore_runs time) hole)
      have picked := observed_inputBranch_eq (state := (_, history)) valid stateValid exposed member received
      apply Head.Step.choose
      change withHistory .receive channel.sender history alt ∈
        [withHistory .receive channel.sender history
          (inputBranch before paths hole channel.sender history first rest)]
      change inputBranch before paths hole channel.sender history first rest = alt at picked
      rw [picked]
      exact List.mem_cons_self

/-- Resolve each input using a receive witnessed at that local history by
a live execution with the fixed peer policy. At other histories select
a default branch. Every such live execution follows the resulting heads
at each of its actions, including every output choice. -/
theorem exists_history_input_pruning [DecidableEq Label]
    (before : Types) (paths : Fin n → Local.Async.Path Act) (hole : Fin n)
    (guarded : (before.endpoints hole).guarded) (distinct : (before.endpoints hole).distinctLabels)
    (valid : ∀ role, Local.Unambiguous (before.endpoints role)) :
    ∃ heads : History → HistoryHead,
      Prunes .receive Local.observes (before.endpoints hole) (Tree.ofHeads heads (before.endpoints hole, [])) ∧
      ∀ (run : Exec), run.states 0 = before → run.Fair → run.Live Configuration.queues Waiting →
        UsesPeerOutputs paths run hole → ∀ time event, event.subject = hole → run.events time = some event →
          Head.Step event.direction (peer event) event.message.1 event.message.2
            (heads ((run.states time).endpoints hole, endpointTrace hole (run.traceBefore time)))
            ((run.states (time + 1)).endpoints hole,
              endpointTrace hole (run.traceBefore time) ++ [endpointAction event]) := by
  obtain ⟨invariant, initial, progress⟩ := Local.validated_observations guarded distinct
  refine ⟨historyHeads before paths hole, ?_, ?_⟩
  · apply Prunes.of_coalgebra .receive _ (fun endpoint state => endpoint = state.1 ∧ invariant endpoint)
    · rintro _ state ⟨rfl, holds⟩
      obtain ⟨head, exposed, _, guarded⟩ := progress state.1 holds
      rw [historyHeads_of_observes exposed]
      exact ⟨head, exposed, pruneHead_rule before paths hole state.2 head guarded⟩
    · exact ⟨rfl, initial⟩
  · intro run starts fair live uses time event active fired
    exact historyHeads_follows_event valid starts fair live uses active fired

end Mpst.Scoped.Async
