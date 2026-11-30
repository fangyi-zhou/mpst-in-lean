import Mpst.Scoped.AsyncPeerExtension

namespace Mpst.Scoped.Async

open _root_.Mpst.Scoped.Local (Head)
open Local.Async (Action Follows Path Prunes Tree)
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

private theorem historyHeads_prunes [DecidableEq Label]
    (before : Types) (paths : Fin n → Path Act) (hole : Fin n)
    (guarded : (before.endpoints hole).guarded) (distinct : (before.endpoints hole).distinctLabels) :
    Prunes .receive Local.observes (before.endpoints hole)
      (Tree.ofHeads (historyHeads before paths hole) (before.endpoints hole, [])) := by
  obtain ⟨invariant, initial, progress⟩ := Local.validated_observations guarded distinct
  apply Prunes.of_coalgebra .receive _ (fun endpoint state => endpoint = state.1 ∧ invariant endpoint)
  · rintro _ state ⟨rfl, holds⟩
    obtain ⟨head, exposed, _, guarded⟩ := progress state.1 holds
    rw [historyHeads_of_observes exposed]
    exact ⟨head, exposed, pruneHead_rule before paths hole state.2 head guarded⟩
  · exact ⟨rfl, initial⟩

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
  refine ⟨historyHeads before paths hole, historyHeads_prunes before paths hole guarded distinct, ?_⟩
  · intro run starts fair live uses time event active fired
    exact historyHeads_follows_event valid starts fair live uses active fired

private theorem headStep_map_inv {A B : Type} {head : Head (Fin n) Label SortName A} {after : B}
    {action : Act} (lift : A → B)
    (step : Head.Step action.direction action.peer action.label action.sorts (head.map lift) after) :
    ∃ next, Head.Step action.direction action.peer action.label action.sorts head next ∧ lift next = after := by
  cases head with
  | «end» => cases step
  | choice direction peer first rest =>
    cases step with
    | choose member =>
      change _ ∈ (first :: rest).map (Local.Alternative.map lift) at member
      obtain ⟨⟨label, sorts, next⟩, offered, mapped⟩ := List.mem_map.mp member
      obtain ⟨rfl, rfl, eq⟩ := Local.Alternative.mk.inj mapped
      exact ⟨next, .choose offered, eq⟩

private theorem historyHeads_step_inv {before : Types} {paths : Fin n → Local.Async.Path Act} {hole : Fin n}
    {state next : History} {action : Act}
    (step : Head.Step action.direction action.peer action.label action.sorts
      (historyHeads before paths hole state) next) :
    Local.Step action.direction action.peer action.label action.sorts state.1 next.1 ∧
      next.2 = state.2 ++ [action] := by
  have existsHead : ∃ h : LocalHead, Local.observes state.1 h := by
    classical
    by_cases exposed : ∃ h : LocalHead, Local.observes state.1 h
    · exact exposed
    · unfold historyHeads at step
      rw [dite_eq_right exposed] at step
      cases step
  obtain ⟨head, exposed⟩ := existsHead
  rw [historyHeads_of_observes exposed] at step
  obtain ⟨actionDirection, actionPeer, actionLabel, actionSorts⟩ := action
  change Head.Step actionDirection actionPeer actionLabel actionSorts (pruneHead before paths hole state.2 head) next at step
  cases head with
  | «end» => cases step
  | choice direction peer first rest =>
    cases direction with
    | send =>
      cases step with
      | choose member =>
        change _ ∈ (first :: rest).map (withHistory .send actionPeer state.2) at member
        obtain ⟨⟨label, sorts, after⟩, offered, mapped⟩ := List.mem_map.mp member
        obtain ⟨labels, payloads, target⟩ := Local.Alternative.mk.inj mapped
        change label = actionLabel at labels
        change sorts = actionSorts at payloads
        exact ⟨Local.observes_step_iff.mp ⟨_, exposed, .choose (by
          change (⟨actionLabel, actionSorts, next.1⟩ : Local.Alternative Label SortName L) ∈ first :: rest
          rw [← labels, ← payloads, ← congrArg Prod.fst target]
          exact offered)⟩, by
          simpa only [withHistory, Local.Alternative.map, labels, payloads] using (congrArg Prod.snd target).symm⟩
    | receive =>
      cases step with
      | choose member =>
        let chosen := inputBranch before paths hole actionPeer state.2 first rest
        have mapped : withHistory .receive actionPeer state.2 chosen = ⟨actionLabel, actionSorts, next⟩ :=
          (List.mem_singleton.mp member).symm
        obtain ⟨labels, payloads, target⟩ := Local.Alternative.mk.inj mapped
        exact ⟨Local.observes_step_iff.mp ⟨_, exposed, .choose (by
          change (⟨actionLabel, actionSorts, next.1⟩ : Local.Alternative Label SortName L) ∈ first :: rest
          rw [← labels, ← payloads, ← congrArg Prod.fst target]
          exact inputBranch_mem before paths hole actionPeer state.2 first rest)⟩, by
          simpa only [withHistory, Local.Alternative.map, labels, payloads] using (congrArg Prod.snd target).symm⟩

private theorem historyHeads_receive_unique {before : Types} {paths : Fin n → Local.Async.Path Act} {hole : Fin n}
    {state first second : History} {peer : Fin n} {label other : Label} {sorts payload : List SortName}
    (left : Head.Step .receive peer label sorts (historyHeads before paths hole state) first)
    (right : Head.Step .receive peer other payload (historyHeads before paths hole state) second) :
    label = other ∧ sorts = payload ∧ first = second := by
  obtain ⟨_, exposed, move⟩ := Local.observes_step_iff.mpr
    (historyHeads_step_inv (action := ⟨.receive, peer, label, sorts⟩) left).1
  cases move with
  | choose _ =>
    rw [historyHeads_of_observes exposed] at left right
    cases left with
    | choose firstMember =>
      cases right with
      | choose secondMember =>
        exact Local.Alternative.mk.inj
          ((List.mem_singleton.mp firstMember).trans (List.mem_singleton.mp secondMember).symm)

private theorem peersDistinct_after_run {role : Fin n} {source target : L} {actions : List Act}
    (initial : Global.peersDistinct role source)
    (trace : Run (fun (act : Act) => Local.Step act.direction act.peer act.label act.sorts)
      actions source target) : Global.peersDistinct role target := by
  induction trace with
  | empty => exact initial
  | cons step _ ih => exact ih (Global.peersDistinct_step initial step).2

private theorem next_selected_of_observed_step {run : Exec} {hole other : Fin n} {start : Nat}
    {direction : Direction} {label : Label} {sorts : List SortName} {next : L}
    (fair : run.Fair) (live : run.Live Configuration.queues Waiting)
    (distinct : Global.peersDistinct hole ((run.states start).endpoints hole))
    (moves : Local.Step direction other label sorts ((run.states start).endpoints hole) next) :
    ∃ i event, run.nextSelected (fun action => action.subject = hole) start = some (i, event) := by
  have separate := (Global.peersDistinct_step distinct moves).1
  cases chosen : run.nextSelected (fun action => action.subject = hole) start with
  | some pair => exact ⟨pair.1, pair.2, by cases pair; rfl⟩
  | none =>
    have impossible := (Cfsm.Execution.nextSelected_none_iff _ _ _).mp chosen
    cases direction with
    | send =>
      let event : Fifo := ⟨.send, ⟨hole, other, separate⟩, (label, sorts)⟩
      obtain ⟨after, enabled⟩ := Configuration.enabled_of_endpoint_step (event := event) moves
        (fun impossible => nomatch impossible)
      obtain ⟨i, later, action, fired, served⟩ := fair start event after enabled
      have owner : action.subject = hole := by simp [Cfsm.Event.subject, served.1, served.2.1, event]
      exact (impossible i later action fired owner).elim
    | receive =>
      let channel : Cfsm.Channel n := ⟨other, hole, Ne.symm separate⟩
      obtain ⟨i, later, message, fired⟩ := live.2 start channel ⟨_, _, _, moves⟩
      exact (impossible i later ⟨.receive, channel, message⟩ fired rfl).elim

private theorem trace_after_selected {run : Exec} {hole : Fin n} {start i : Nat} {event : Fifo}
    (selected : run.nextSelected (fun action => action.subject = hole) start = some (i, event)) :
    endpointTrace hole (run.traceBefore (i + 1)) =
      endpointTrace hole (run.traceBefore start) ++ [endpointAction event] := by
  obtain ⟨_, fires, active, _⟩ := Cfsm.Execution.nextSelected_spec selected
  rw [Cfsm.Execution.traceBefore_succ, endpointTrace_append, endpointTrace_before_selected selected, fires]
  simp [endpointTrace, active]

private theorem atIndex_after_prepend (history : List Act) (tail : Path Act) :
    (Path.prepend history tail).atIndex history.length = tail.atIndex 0 := by
  induction history with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem history_path_realized {before : Types} {paths : Fin n → Path Act} {hole : Fin n}
    {run : Exec} {target : Path Act}
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (separate : Global.peersDistinct hole (before.endpoints hole))
    (starts : run.states 0 = before) (fair : run.Fair) (live : run.Live Configuration.queues Waiting)
    (uses : UsesPeerOutputs paths run hole)
    (prefers : ∀ time event action, run.events time = some event → event.direction = .send →
      event.subject = hole →
      let history := endpointTrace event.subject (run.traceBefore time)
      (∃ tail, target = Path.prepend history tail) →
      target.atIndex history.length = some action →
      action.direction = .send →
      (∃ next, Local.Step .send action.peer action.label action.sorts
        ((run.states time).endpoints event.subject) next) →
      endpointAction event = action)
    (follows : Follows Tree.observes (Tree.ofHeads (historyHeads before paths hole) (before.endpoints hole, [])) target) :
    endpointPath run hole 0 = target := by
  let heads := historyHeads before paths hole
  let state (i : Nat) : History := ((run.states i).endpoints hole, endpointTrace hole (run.traceBefore i))
  have agreesAt (index : Nat) (start : Nat) (suffix : Path Act)
      (walk : Follows Tree.observes (Tree.ofHeads heads (state start)) suffix)
      (agreedPrefix : target = Path.prepend (state start).2 suffix) :
      (endpointPath run hole start).atIndex index = suffix.atIndex index := by
    induction index generalizing start suffix with
    | zero | succ index ih =>
      rcases (Follows.eq_1 _ _ _).mp walk with ⟨stopped, endHead⟩ | ⟨action, tree, head, move, tail⟩
      · have noNext : run.nextSelected (fun event => event.subject = hole) start = none := by
          cases selected : run.nextSelected (fun event => event.subject = hole) start with
          | none => rfl
          | some pair =>
            obtain ⟨i, event⟩ := pair
            obtain ⟨bounds, fires, active, inactive⟩ := Cfsm.Execution.nextSelected_spec selected
            have actual := historyHeads_follows_event valid starts fair live uses active fires
            rw [endpoint_idle bounds inactive, endpointTrace_before_selected selected] at actual
            change Head.Step _ _ _ _ (heads (state start)) _ at actual
            rw [Tree.observes, Tree.head_ofHeads] at endHead
            generalize heads (state start) = visible at endHead actual
            cases visible with
            | «end» => cases actual
            | choice => cases endHead
        rw [Path.eq_end stopped, Path.eq_end (endpointPath_ended_iff.mpr noNext)]
      · obtain ⟨_, exposed, planned⟩ := move
        rw [Tree.observes, Tree.head_ofHeads] at exposed
        rw [← exposed] at planned
        obtain ⟨next, typedHead, treeEq⟩ := headStep_map_inv (action := action) (Tree.ofHeads heads) planned
        obtain ⟨typed, nextHistory⟩ := historyHeads_step_inv (action := action) typedHead
        have trace := Configuration.endpoint_run (run.traceBefore_runs start) hole
        have distinct := peersDistinct_after_run (starts.symm ▸ separate) trace
        obtain ⟨i, event, selected⟩ := next_selected_of_observed_step fair live distinct typed
        obtain ⟨bounds, fires, active, inactive⟩ := Cfsm.Execution.nextSelected_spec selected
        have idle := endpoint_idle bounds inactive
        have sameTrace := endpointTrace_before_selected selected
        have actual := historyHeads_follows_event valid starts fair live uses active fires
        rw [idle, sameTrace] at actual
        have acts := endpointPath_step selected
        have sameControl := typed.direction_peer acts.2.1
        have sameAction : endpointAction event = action := by
          cases direction : action.direction with
          | send =>
            have sent := sameControl.1.symm.trans direction
            have atHistory : target = Path.prepend (endpointTrace event.subject (run.traceBefore i)) suffix := by
              rwa [active, sameTrace]
            refine prefers i event action fires sent active ⟨suffix, atHistory⟩
              (by rw [atHistory, atIndex_after_prepend]; exact head) direction ⟨next.1, ?_⟩
            rw [active, idle]
            simpa only [direction] using typed
          | receive =>
            have received := sameControl.1.symm.trans direction
            have samePeer := sameControl.2
            have plannedReceive : Head.Step .receive action.peer action.label action.sorts (heads (state start)) next := by
              simpa only [direction] using typedHead
            have actualReceive : Head.Step .receive action.peer event.message.1 event.message.2 (heads (state start))
                ((run.states (i + 1)).endpoints hole, (state start).2 ++ [endpointAction event]) := by
              simpa only [received, ← samePeer] using actual
            obtain ⟨label, sorts, _⟩ := historyHeads_receive_unique plannedReceive actualReceive
            obtain ⟨dir, other, name, payload⟩ := action
            change dir = .receive at direction
            change other = peer event at samePeer
            change name = event.message.1 at label
            change payload = event.message.2 at sorts
            simp only [endpointAction, direction, samePeer, label, sorts, received]
        have localStep : Local.Step (endpointAction event).direction (endpointAction event).peer
            (endpointAction event).label (endpointAction event).sorts (state start).1 (state (i + 1)).1 := acts.2.1
        rw [sameAction] at localStep
        have validState := unambiguous_after_run (starts.symm ▸ valid hole) trace
        have nextEq : next = state (i + 1) := by
          apply Prod.ext (validState.step_unique typed localStep)
          change next.2 = endpointTrace hole (run.traceBefore (i + 1))
          rw [nextHistory, trace_after_selected selected, sameAction]
        have pathEq : target = Path.prepend (state (i + 1)).2 suffix.tail := by
          have atNext := trace_after_selected selected
          change (state (i + 1)).2 = (state start).2 ++ [endpointAction event] at atNext
          rw [atNext, sameAction, Path.prepend_append, Path.prepend_cons, Path.prepend_nil, ← Path.eq_cons head]
          exact agreedPrefix
        rw [← treeEq, nextEq] at tail
        first
        | exact acts.1.trans ((congrArg some sameAction).trans head.symm)
        | change (endpointPath run hole start).tail.atIndex index = suffix.tail.atIndex index
          rw [acts.2.2]
          exact ih (i + 1) suffix.tail tail pathEq
  apply Path.ext
  funext index
  apply agreesAt index 0 target
  · simpa [state, starts, Cfsm.Execution.traceBefore, endpointTrace] using follows
  · simp [state, Cfsm.Execution.traceBefore, endpointTrace]

/-- Every maximal path of this single-input pruning can be realized at
the hole of a fair reference execution. The peers use the same fixed
output policy for every path. -/
theorem exists_realizable_input_pruning [DecidableEq Label]
    (before : Types) (paths : Fin n → Path Act) (hole : Fin n)
    (guarded : (before.endpoints hole).guarded) (distinct : (before.endpoints hole).distinctLabels)
    (valid : ∀ role, Local.Unambiguous (before.endpoints role))
    (separate : Global.peersDistinct hole (before.endpoints hole))
    (live : Cfsm.Live Configuration.step Configuration.queues Waiting before) :
    ∃ tree, Prunes .receive Local.observes (before.endpoints hole) tree ∧
      ∀ path, Follows Tree.observes tree path →
        ∃ run : Exec, run.states 0 = before ∧ run.Fair ∧ UsesPeerOutputs paths run hole ∧
          endpointPath run hole 0 = path := by
  refine ⟨_, historyHeads_prunes before paths hole guarded distinct, ?_⟩
  intro path follows
  obtain ⟨run, starts, fair, uses, prefers⟩ := exists_fair_preferring_hole_outputs before paths hole path
  exact ⟨run, starts, fair, uses,
    history_path_realized valid separate starts fair (live run starts fair) uses prefers follows⟩

end Mpst.Scoped.Async
