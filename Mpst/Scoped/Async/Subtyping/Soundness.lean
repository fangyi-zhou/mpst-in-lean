import Mpst.Scoped.Async.Pruning.Input

namespace Mpst.Scoped.Async

open Local.Async (Action AsyncSub Follows Path Prunes Refines Tree)

variable {n : Nat} {Label SortName Control : Type}
variable {transition : EndpointTransition n Label SortName Control}
variable {observe : Local.Observe (Fin n) Label SortName Control}

local notation "L" => Endpoint n Label SortName
local notation "Act" => Action (Fin n) Label SortName
local notation "Fifo" => FifoEvent n Label SortName
local notation "Product" => Configuration n Label SortName Control
local notation "ProductStep" => Configuration.stepWith transition
local notation "ProductExec" => Cfsm.Execution ProductStep
local notation "LocalMove" => EndpointTransition.onAction transition
local notation "ProductWaiting" => Configuration.waitingWith transition
local notation "Types" => Configuration n Label SortName
local notation "Exec" => Cfsm.Execution (Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "BranchTree" => Tree (Fin n) Label SortName

private abbrev Waiting : Types → Cfsm.Channel n → Prop :=
  fun state channel => Local.Ready (state.endpoints channel.receiver) .receive channel.sender

private theorem labels_of_menu {A B : Type} {related : A → B → Prop}
    {first : List (Local.Alternative Label SortName A)} {last : List (Local.Alternative Label SortName B)}
    (menu : Local.Async.Pruning.Menu related first last) :
    first.map Local.Alternative.label = last.map Local.Alternative.label := by
  induction menu with
  | nil => rfl
  | cons label _ _ _ ih => simp only [List.map_cons, label, ih]

private theorem pruned_steps_unique {before : Control} {tree left right : BranchTree} {action : Act}
    (prunes : Prunes .send observe before tree) (valid : observe.Unambiguous before)
    (first : Local.ObservedStep Tree.observes action.direction action.peer action.label action.sorts tree left)
    (second : Local.ObservedStep Tree.observes action.direction action.peer action.label action.sorts tree right) :
    left = right := by
  obtain ⟨head, observed, rule⟩ := prunes.heads
  have unique : (tree.head.alternatives.map Local.Alternative.label).Nodup := by
    have source := valid.labels observed
    generalize tree.head = selected at rule ⊢
    cases rule with
    | «end» => simp [Local.Head.alternatives]
    | select _ => simp [Local.Head.alternatives]
    | retain _ menu =>
      simp only [Local.Head.alternatives] at source ⊢
      rw [← labels_of_menu menu]
      exact source
  obtain ⟨_, seen, moved⟩ := first
  obtain ⟨_, exposed, follows⟩ := second
  exact (seen.symm ▸ moved : Local.Head.Step _ _ _ _ tree.head _).deterministic unique (exposed.symm ▸ follows)

private theorem pruned_send_actions_eq {before : Control} {tree left right : BranchTree} {peer : Fin n}
    {first second : Label × List SortName}
    (prunes : Prunes .send observe before tree)
    (step : Local.ObservedStep Tree.observes .send peer first.1 first.2 tree left)
    (other : Local.ObservedStep Tree.observes .send peer second.1 second.2 tree right) :
    first = second := by
  obtain ⟨_, _, rule⟩ := prunes.heads
  obtain ⟨head, same, firstStep⟩ := step
  obtain ⟨_, seen, secondStep⟩ := other
  change tree.head = head at same
  rw [same] at rule
  have agree := Tree.observes_functional same seen
  rw [← agree] at secondStep
  cases firstStep with
  | choose firstMember =>
    cases rule with
    | select _ =>
      cases secondStep with
      | choose secondMember =>
        obtain ⟨label, sorts, _⟩ := Local.Alternative.mk.inj
          ((List.mem_singleton.mp firstMember).trans (List.mem_singleton.mp secondMember).symm)
        exact Prod.ext label sorts
    | retain impossible _ => exact (impossible rfl).elim

private theorem follows_at_head {tree : BranchTree} {path : Path Act} {action : Act}
    (walk : Follows Tree.observes tree path) (head : path.atIndex 0 = some action) :
    ∃ next, Local.ObservedStep Tree.observes action.direction action.peer action.label action.sorts tree next ∧
      Follows Tree.observes next path.tail := by
  rcases (Follows.eq_1 _ _ _).mp walk with ⟨done, _⟩ | ⟨other, next, visible, move, rest⟩
  · cases done.symm.trans head
  · obtain rfl := Option.some.inj (visible.symm.trans head)
    exact ⟨next, move, rest⟩

private theorem follows_has_step {tree next : BranchTree} {path : Path Act} {action : Act}
    (walk : Follows Tree.observes tree path)
    (offered : Local.ObservedStep Tree.observes action.direction action.peer action.label action.sorts tree next) :
    ∃ first after, path.atIndex 0 = some first ∧
      Local.ObservedStep Tree.observes first.direction first.peer first.label first.sorts tree after ∧
      Follows Tree.observes after path.tail := by
  rcases (Follows.eq_1 _ _ _).mp walk with ⟨_, ended⟩ | next
  · obtain ⟨_, head, step⟩ := offered
    rw [Tree.observes, ended] at head
    cases head
    cases step
  · exact next

private theorem atIndex_after_prepend (history : List Act) (tail : Path Act) :
    (Path.prepend history tail).atIndex history.length = tail.atIndex 0 := by
  induction history with
  | nil => rfl
  | cons _ _ ih => exact ih

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

private theorem same_at_hole_with {run reference : ProductExec} {hole : Fin n} {chosen remaining : Path Act}
    {tree first next : BranchTree} {action : Act} {time : Nat} {event : Fifo}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (queues : (run.states 0).queues = (reference.states 0).queues)
    (samePeers : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (related : Refines chosen (endpointPath reference hole 0))
    (exposes : chosen = Path.prepend (endpointTrace hole (run.traceBefore time)) (Path.cons action remaining))
    (prunes : Prunes .send observe ((run.states time).endpoints hole) tree)
    (active : event.subject = hole) (fired : run.events time = some event)
    (firstMove : Local.ObservedStep Tree.observes event.direction (peer event) event.message.1 event.message.2 tree first)
    (nextMove : Local.ObservedStep Tree.observes action.direction action.peer action.label action.sorts tree next) :
    endpointAction event = action := by
  obtain ⟨_, planned, _⟩ := prunes.back_step nextMove
  have actual := (Cfsm.Execution.event_step fired).1
  rw [active] at actual
  obtain ⟨direction, other⟩ := (steps.mpr actual).direction_peer functional planned
  obtain ⟨sent, channel, label, sorts⟩ := event
  obtain ⟨picked, participant, name, payload⟩ := action
  change sent = picked at direction
  subst picked
  change peer ⟨sent, channel, (label, sorts)⟩ = participant at other
  subst participant
  have messages : (label, sorts) = (name, payload) := by
    cases sent with
    | send => exact pruned_send_actions_eq prunes firstMove nextMove
    | receive =>
      change channel.receiver = hole at active
      subst hole
      exact receive_eq_of_refined_prefix_with functional steps fair live copies queues samePeers valid related exposes fired
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj messages
  rfl

/-- A selected SISO refinement through the replacement's single-output
pruning must extend its executed trace when a live reference realizes
the other side and copies peer outputs. -/
theorem covers_of_realized_refinement_with {run reference : ProductExec} {hole : Fin n} {tree : BranchTree}
    {known chosen : Path Act}
    (fair : reference.Fair) (live : reference.Live Configuration.queues ProductWaiting)
    (copies : CopiesPeerOutputs reference run hole)
    (queues : (run.states 0).queues = (reference.states 0).queues)
    (samePeers : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, observe.Unambiguous ((run.states 0).endpoints role))
    (validPeers : ∀ role, role ≠ hole → observe.Unambiguous ((reference.states 0).endpoints role))
    (prunes : Prunes .send observe ((run.states 0).endpoints hole) tree)
    (first : Follows Tree.observes tree known) (follows : Follows Tree.observes tree chosen)
    (covers : known.Extends (endpointPath run hole 0))
    (related : Refines chosen (endpointPath reference hole 0)) :
    chosen.Extends (endpointPath run hole 0) := by
  let history time := endpointTrace hole (run.traceBefore time)
  have shared (time : Nat) : ∃ rest first last,
      Prunes .send observe ((run.states time).endpoints hole) rest ∧
      observe.Unambiguous ((run.states time).endpoints hole) ∧
      Follows Tree.observes rest first ∧ Follows Tree.observes rest last ∧
      known = Path.prepend (history time) first ∧ chosen = Path.prepend (history time) last := by
    induction time with
    | zero => exact ⟨tree, known, chosen, prunes, valid hole, first, follows, rfl, rfl⟩
    | succ time ih =>
      obtain ⟨rest, first, last, remains, unambiguous, firstWalk, lastWalk, firstPrefix, lastPrefix⟩ := ih
      have trace : history (time + 1) = history time ++ endpointTrace hole (run.events time).toList := by
        simp only [history, Cfsm.Execution.traceBefore_succ, endpointTrace_append]
      cases fired : run.events time with
      | none =>
        have stopped := run.follows time
        simp only [Cfsm.ExecutionStep, fired] at stopped
        have unchanged : history (time + 1) = history time := by simp [trace, fired, endpointTrace]
        exact ⟨rest, first, last, stopped.1 ▸ remains, stopped.1 ▸ unambiguous,
          firstWalk, lastWalk, unchanged.symm ▸ firstPrefix, unchanged.symm ▸ lastPrefix⟩
      | some event =>
        have step := Cfsm.Execution.event_step fired
        by_cases active : event.subject = hole
        · have localStep := step.1
          rw [active] at localStep
          have extended : history (time + 1) = history time ++ [endpointAction event] := by
            simp [trace, fired, endpointTrace, active]
          have projection := endpointPath_prepend_traceBefore run hole time
          have atEvent : (endpointPath run hole 0).atIndex (history time).length = some (endpointAction event) := by
            rw [projection, atIndex_after_prepend]
            exact endpointPath_head_of_fired fired active
          have firstAtHead : first.atIndex 0 = some (endpointAction event) := by
            have enacted := covers (history time).length _ atEvent
            rw [firstPrefix, atIndex_after_prepend] at enacted
            exact enacted
          obtain ⟨after, firstMove, firstTail⟩ := follows_at_head firstWalk firstAtHead
          obtain ⟨action, next, nextHead, nextMove, nextTail⟩ :=
            follows_has_step (action := endpointAction event) lastWalk firstMove
          have exposes : chosen = Path.prepend (history time) (Path.cons action last.tail) :=
            lastPrefix.trans (congrArg (Path.prepend (history time)) (Path.eq_cons nextHead))
          have sameAction := same_at_hole_with functional steps fair live copies queues samePeers validPeers related exposes
            remains active fired firstMove nextMove
          have corrected : Local.ObservedStep Tree.observes (endpointAction event).direction
              (endpointAction event).peer (endpointAction event).label (endpointAction event).sorts rest next :=
            sameAction.symm ▸ nextMove
          have afterEq := pruned_steps_unique (action := endpointAction event) remains unambiguous firstMove corrected
          obtain ⟨remainingType, protects, pruned⟩ := remains.back_step firstMove
          have typeEq := unambiguous.step_unique functional protects (steps.mpr localStep)
          rw [typeEq] at pruned
          refine ⟨after, first.tail, last.tail, pruned, unambiguous.step (steps.mpr localStep),
            firstTail, afterEq.symm ▸ nextTail, ?_, ?_⟩
          · rw [extended, Path.prepend_append, Path.prepend_cons, Path.prepend_nil, ← Path.eq_cons firstAtHead]
            exact firstPrefix
          · rw [extended, sameAction, Path.prepend_append, Path.prepend_cons, Path.prepend_nil, ← Path.eq_cons nextHead]
            exact lastPrefix
        · have idle := step.2.1 hole (Ne.symm active)
          have unchanged : history (time + 1) = history time := by simp [trace, fired, endpointTrace, active]
          exact ⟨rest, first, last, idle.symm ▸ remains, idle.symm ▸ unambiguous,
            firstWalk, lastWalk, unchanged.symm ▸ firstPrefix, unchanged.symm ▸ lastPrefix⟩
  apply endpointPath_extends_of_prefixes
  intro time
  obtain ⟨_, _, last, _, _, _, _, _, exactPrefix⟩ := shared time
  exact ⟨last, exactPrefix⟩

end Observed

theorem covers_of_realized_refinement {run reference : Exec} {hole : Fin n} {tree : BranchTree}
    {known chosen : Path Act}
    (fair : reference.Fair) (live : reference.Live Configuration.queues Waiting)
    (copies : CopiesPeerOutputs reference run hole)
    (queues : (run.states 0).queues = (reference.states 0).queues)
    (samePeers : ∀ role, role ≠ hole → (reference.states 0).endpoints role = (run.states 0).endpoints role)
    (valid : ∀ role, Local.Unambiguous ((run.states 0).endpoints role))
    (validPeers : ∀ role, role ≠ hole → Local.Unambiguous ((reference.states 0).endpoints role))
    (prunes : Prunes .send Local.observes ((run.states 0).endpoints hole) tree)
    (first : Follows Tree.observes tree known) (follows : Follows Tree.observes tree chosen)
    (covers : known.Extends (endpointPath run hole 0))
    (related : Refines chosen (endpointPath reference hole 0)) :
    chosen.Extends (endpointPath run hole 0) :=
  covers_of_realized_refinement_with Local.observes_functional Local.observes_step_iff
    fair live copies queues samePeers (fun role => (valid role).observed)
    (fun role outside => (validPeers role outside).observed) prunes first follows covers related

private theorem endpoint_observations_at_time [DecidableEq Label] {run : Exec} {role : Fin n}
    (guarded : ((run.states 0).endpoints role).guarded)
    (distinct : ((run.states 0).endpoints role).distinctLabels)
    (separate : Global.peersDistinct role ((run.states 0).endpoints role)) :
    ∀ time, (∃ head, Local.observes ((run.states time).endpoints role) head) ∧
      Global.peersDistinct role ((run.states time).endpoints role) := by
  obtain ⟨invariant, initial, progress⟩ := Local.validated_observations guarded distinct
  have preserves {source target : L} {actions : List Act}
      (walk : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
        actions source target) (inv : invariant source) (peers : Global.peersDistinct role source) :
      invariant target ∧ Global.peersDistinct role target := by
    induction walk with
    | empty => exact ⟨inv, peers⟩
    | cons step _ ih =>
      obtain ⟨_, exposed, moved⟩ := Local.observes_step_iff.mpr step
      obtain ⟨_, head, _, children⟩ := progress _ inv
      obtain rfl := Local.observes_functional head exposed
      cases moved with
      | choose member =>
        exact ih (children _ member) (Global.peersDistinct_step peers step).2
  intro time
  obtain ⟨active, peers⟩ :=
    preserves (Configuration.endpoint_run (run.traceBefore_runs time) role) initial separate
  obtain ⟨head, exposed, _, _⟩ := progress _ active
  exact ⟨⟨head, exposed⟩, peers⟩

private theorem validation_progress {initial : Control} (valid : observe.Validated initial) :
    ∃ invariant : Control → Prop, invariant initial ∧
      ∀ state, invariant state → ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next := by
  obtain ⟨invariant, starts, progress⟩ := valid
  refine ⟨invariant, starts, ?_⟩
  intro state holds
  obtain ⟨head, seen, _, children⟩ := progress state holds
  exact ⟨head, seen, children⟩

private theorem endpointPath_maximal_of_validation_with
    (functional : observe.Functional) (steps : observe.StepIff transition) {run : ProductExec} {role : Fin n}
    (fair : run.Fair) (live : run.Live Configuration.queues ProductWaiting)
    (validated : observe.Validated ((run.states 0).endpoints role))
    (separate : transition.PeersDistinct role ((run.states 0).endpoints role)) :
    Follows observe ((run.states 0).endpoints role) (endpointPath run role 0) := by
  obtain ⟨invariant, initial, progress⟩ := validation_progress validated
  have preserve {source target : Control} {actions : List Act}
      (walk : Run LocalMove actions source target) (valid : invariant source) : invariant target := by
    induction walk with
    | empty => exact valid
    | cons step _ ih =>
      obtain ⟨_, exposed, moved⟩ := steps.mpr step
      obtain ⟨_, head, children⟩ := progress _ valid
      obtain rfl := functional head exposed
      cases moved with
      | choose member => exact ih (children _ member)
  refine endpointPath_follows_of_live_with steps run role fair live ?_ ?_ 0
  · intro time
    have reachable := Configuration.endpoint_run_with (run.traceBefore_runs time) role
    obtain ⟨head, exposed, _⟩ := progress _ (preserve reachable initial)
    exact ⟨head, exposed⟩
  · intro time direction other first rest exposed
    have move : Local.ObservedStep observe direction other first.label first.sorts
        ((run.states time).endpoints role) first.next :=
      ⟨_, exposed, .choose (by cases first; exact List.mem_cons_self)⟩
    exact separate (Configuration.endpoint_run_with (run.traceBefore_runs time) role) (steps.mp move)

/-- A fair run schedules all of a send-only endpoint's actions. Its
projected path is maximal even before liveness of the full run is known. -/
theorem endpointPath_maximal_of_sends [DecidableEq Label] {run : Exec} {role : Fin n}
    (fair : run.Fair) (guarded : ((run.states 0).endpoints role).guarded)
    (distinct : ((run.states 0).endpoints role).distinctLabels)
    (separate : Global.peersDistinct role ((run.states 0).endpoints role))
    (sends : ((run.states 0).endpoints role).AllGuards (fun guard => guard.1 = .send)) :
    Follows Local.observes ((run.states 0).endpoints role) (endpointPath run role 0) := by
  have ready := endpoint_observations_at_time guarded distinct separate
  have preserves {source target : L} {actions : List Act}
      (walk : Run (fun (action : Act) => Local.Step action.direction action.peer action.label action.sorts)
        actions source target) (allowed : source.AllGuards (fun guard => guard.1 = .send)) :
      target.AllGuards (fun guard => guard.1 = .send) := by
    induction walk with
    | empty => exact allowed
    | cons step _ ih => exact ih (step.allGuards allowed).2
  apply endpointPath_follows run role ?_ 0
  intro time ended
  obtain ⟨⟨head, exposed⟩, peers⟩ := ready time
  cases head with
  | «end» => exact exposed
  | choice direction peer first rest =>
    have moves := Local.observes_step_iff.mp
      (show Local.ObservedStep Local.observes direction peer first.label first.sorts
          ((run.states time).endpoints role) first.next from
        ⟨_, exposed, .choose (by cases first; exact List.mem_cons_self)⟩)
    have allowed := preserves (Configuration.endpoint_run (run.traceBefore_runs time) role) sends
    have send : direction = .send := (moves.allGuards allowed).1
    subst direction
    let event : Fifo := ⟨.send, ⟨role, peer, (Global.peersDistinct_step peers moves).1⟩,
      (first.label, first.sorts)⟩
    obtain ⟨_, enabled⟩ := Configuration.enabled_of_endpoint_step (event := event) moves
      (fun impossible => nomatch impossible)
    exact (no_enabled_of_endpointPath_ended fair ended (Nat.le_refl time) (event := event) rfl enabled).elim

section Observed

variable (functional : observe.Functional) (steps : observe.StepIff transition)

include functional steps

/-- For an individual fair run, refinement of its actual maximal path at
the hole suffices for liveness. The target path may depend on the reference
input pruning that fixes the peers' output policy. -/
theorem Configuration.execution_live_of_endpoint_path_refinement_with
    {run : ProductExec} {expected : Product} {hole : Fin n} (fair : run.Fair)
    (valid : ∀ role, observe.Validated (expected.endpoints role) ∧ transition.PeersDistinct role (expected.endpoints role))
    (validHole : observe.Unambiguous ((run.states 0).endpoints hole))
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = expected.endpoints role)
    (queues : (run.states 0).queues = expected.queues)
    (live : Cfsm.Live ProductStep Configuration.queues ProductWaiting expected)
    (maximal : Follows observe ((run.states 0).endpoints hole) (endpointPath run hole 0))
    (findMatch : ∀ tree, Prunes .receive observe (expected.endpoints hole) tree →
      ∃ path, Follows Tree.observes tree path ∧ Refines (endpointPath run hole 0) path) :
    run.Live Configuration.queues ProductWaiting := by
  have unique (role : Fin n) := Local.Observe.Validated.unambiguous functional (valid role).1
  obtain ⟨invariant, initial, progress⟩ := validation_progress (valid hole).1
  obtain ⟨tree, pruned, realizes⟩ :=
    exists_realizable_input_pruning_with functional steps expected (fun role => endpointPath run role 0) hole
      progress initial unique (valid hole).2 live
  obtain ⟨path, follows, refined⟩ := findMatch tree pruned
  obtain ⟨reference, begins, referenceFair, uses, referencePath⟩ := realizes path follows
  have referenceLive := live reference begins referenceFair
  have samePeers (role : Fin n) (outside : role ≠ hole) :
      (reference.states 0).endpoints role = (run.states 0).endpoints role := by
    rw [begins, sameTypes role outside]
  have copies := uses.copiesReplacement functional steps samePeers (fun role _ => begins.symm ▸ unique role)
  apply live_of_refined_path_with_copied_outputs_with functional steps fair referenceFair referenceLive copies
    (begins.symm ▸ queues) (fun role outside => (samePeers role outside).symm)
    maximal (referencePath.symm ▸ refined) (fun _ _ taken => taken)
  · intro role
    by_cases atHole : role = hole
    · exact atHole.symm ▸ validHole
    · exact (sameTypes role atHole).symm ▸ unique role
  · intro role _
    obtain ⟨validated, separate⟩ := valid role
    exact endpointPath_maximal_of_validation_with functional steps referenceFair referenceLive
      (begins.symm ▸ validated) (begins.symm ▸ separate)

/-- Asynchronous subtyping preserves FIFO liveness when replacing one
endpoint in a live typed configuration with identical initial queues. -/
theorem Configuration.live_of_async_subtype_with {candidate expected : Product} {hole : Fin n}
    (subtype : AsyncSub observe observe (candidate.endpoints hole) (expected.endpoints hole))
    (validated : observe.Validated (candidate.endpoints hole))
    (valid : ∀ role, observe.Validated (expected.endpoints role) ∧ transition.PeersDistinct role (expected.endpoints role))
    (sameTypes : ∀ role, role ≠ hole → candidate.endpoints role = expected.endpoints role)
    (queues : candidate.queues = expected.queues)
    (live : Cfsm.Live ProductStep Configuration.queues ProductWaiting expected) :
    Cfsm.Live ProductStep Configuration.queues ProductWaiting candidate := by
  intro run starts fair
  have validExpected (role : Fin n) : observe.Unambiguous (expected.endpoints role) :=
    Local.Observe.Validated.unambiguous functional (valid role).1
  have validRun (role : Fin n) : observe.Unambiguous ((run.states 0).endpoints role) := by
    rw [starts]
    by_cases isHole : role = hole
    · subst role
      exact Local.Observe.Validated.unambiguous functional validated
    · rw [sameTypes role isHole]
      exact validExpected role
  obtain ⟨candidateInvariant, candidateInitial, candidateProgress⟩ := validation_progress validated
  obtain ⟨outputTree, known, outputPrunes, knownFollows, knownCovers⟩ :=
    exists_pruning_of_execution_with functional (fun move => steps.mpr move) run hole .send 0
      candidateProgress (starts.symm ▸ candidateInitial)
  obtain ⟨expectedInvariant, expectedInitial, expectedProgress⟩ := validation_progress (valid hole).1
  obtain ⟨inputTree, inputPrunes, realizes⟩ :=
    exists_realizable_input_pruning_with functional steps expected (fun role => endpointPath run role 0) hole
      expectedProgress expectedInitial validExpected (valid hole).2 live
  obtain ⟨chosen, path, chosenFollows, pathFollows, refines⟩ :=
    subtype outputTree (starts ▸ outputPrunes) inputTree inputPrunes
  obtain ⟨reference, begins, referenceFair, uses, refPath⟩ := realizes path pathFollows
  have referenceLive := live reference begins referenceFair
  have samePeers (role : Fin n) (outside : role ≠ hole) :
      (reference.states 0).endpoints role = (run.states 0).endpoints role := by
    rw [begins, starts, sameTypes role outside]
  have validPeers (role : Fin n) (_ : role ≠ hole) : observe.Unambiguous ((reference.states 0).endpoints role) :=
    begins.symm ▸ validExpected role
  have sameQueues : (run.states 0).queues = (reference.states 0).queues := by
    rw [starts, begins, queues]
  have copies := uses.copiesReplacement functional steps samePeers validPeers
  have related : Refines chosen (endpointPath reference hole 0) := refPath.symm ▸ refines
  have covers := covers_of_realized_refinement_with functional steps referenceFair referenceLive copies sameQueues samePeers
    validRun validPeers outputPrunes knownFollows chosenFollows knownCovers related
  apply live_of_refined_path_with_copied_outputs_with functional steps fair referenceFair referenceLive copies sameQueues
    (fun role outside => (samePeers role outside).symm) (outputPrunes.source_path chosenFollows)
    related covers validRun
  intro role _
  obtain ⟨validated, separate⟩ := valid role
  exact endpointPath_maximal_of_validation_with functional steps referenceFair referenceLive
    (begins.symm ▸ validated) (begins.symm ▸ separate)

/-- The one-endpoint theorem extends to pointwise replacement of every
role, preserving the common initial FIFO queues. -/
theorem Configuration.live_of_async_subtypes_with {candidate expected : Product}
    (subtypes : ∀ role, AsyncSub observe observe (candidate.endpoints role) (expected.endpoints role))
    (validCandidate : ∀ role, observe.Validated (candidate.endpoints role) ∧ transition.PeersDistinct role (candidate.endpoints role))
    (validExpected : ∀ role, observe.Validated (expected.endpoints role) ∧ transition.PeersDistinct role (expected.endpoints role))
    (queues : candidate.queues = expected.queues)
    (live : Cfsm.Live ProductStep Configuration.queues ProductWaiting expected) :
    Cfsm.Live ProductStep Configuration.queues ProductWaiting candidate := by
  let changeRoles (replaced : List (Fin n)) : Product :=
    ⟨fun role => if role ∈ replaced then candidate.endpoints role else expected.endpoints role, expected.queues⟩
  have stages : ∀ replaced, Cfsm.Live ProductStep Configuration.queues ProductWaiting (changeRoles replaced) := by
    intro replaced
    induction replaced with
    | nil =>
      have same : changeRoles [] = expected := by
        cases expected
        simp [changeRoles]
      exact same.symm ▸ live
    | cons added replaced previous =>
      by_cases wasReplaced : added ∈ replaced
      · have same : changeRoles (added :: replaced) = changeRoles replaced := by
          have endpoints : (changeRoles (added :: replaced)).endpoints = (changeRoles replaced).endpoints := by
            funext role
            by_cases atAdded : role = added
            · subst role
              simp [changeRoles, wasReplaced]
            · simp [changeRoles, atAdded]
          exact congrArg (fun endpoints => Configuration.mk endpoints expected.queues) endpoints
        exact same.symm ▸ previous
      · have subtype : AsyncSub observe observe
            ((changeRoles (added :: replaced)).endpoints added) ((changeRoles replaced).endpoints added) := by
          simpa [changeRoles, wasReplaced] using subtypes added
        have atAdded : (changeRoles (added :: replaced)).endpoints added = candidate.endpoints added := by
          simp [changeRoles]
        apply Configuration.live_of_async_subtype_with functional steps subtype
          (atAdded.symm ▸ (validCandidate added).1) ?_ ?_ rfl previous
        · intro role
          by_cases done : role ∈ replaced
          · simpa [changeRoles, done] using validCandidate role
          · simpa [changeRoles, done] using validExpected role
        · intro role other
          simp [changeRoles, other]
  have same : changeRoles (List.finRange n) = candidate := by
    have endpoints : (changeRoles (List.finRange n)).endpoints = candidate.endpoints := by
      funext role
      simp [changeRoles, List.mem_finRange]
    cases candidate with
    | mk programs buffers =>
      change Configuration.mk (changeRoles (List.finRange n)).endpoints expected.queues =
        Configuration.mk programs buffers
      exact Configuration.mk.injEq _ _ _ _ |>.mpr ⟨endpoints, queues.symm⟩
  exact same ▸ stages (List.finRange n)
end Observed

theorem Configuration.execution_live_of_endpoint_path_refinement [DecidableEq Label]
    {run : Exec} {expected : Types} {hole : Fin n} (fair : run.Fair)
    (valid : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (validHole : Local.Unambiguous ((run.states 0).endpoints hole))
    (sameTypes : ∀ role, role ≠ hole → (run.states 0).endpoints role = expected.endpoints role)
    (queues : (run.states 0).queues = expected.queues)
    (live : Cfsm.Live Configuration.step Configuration.queues Waiting expected)
    (maximal : Follows Local.observes ((run.states 0).endpoints hole) (endpointPath run hole 0))
    (findMatch : ∀ tree, Prunes .receive Local.observes (expected.endpoints hole) tree →
      ∃ path, Follows Tree.observes tree path ∧ Refines (endpointPath run hole 0) path) :
    run.Live Configuration.queues Waiting :=
  Configuration.execution_live_of_endpoint_path_refinement_with Local.observes_functional Local.observes_step_iff
    fair (fun role => ⟨Local.validated_observations (valid role).1 (valid role).2.1,
      Global.peersDistinct_transition (valid role).2.2⟩) validHole.observed sameTypes queues live maximal findMatch

theorem Configuration.live_of_async_subtype [DecidableEq Label] {candidate expected : Types} {hole : Fin n}
    (subtype : AsyncSub Local.observes Local.observes (candidate.endpoints hole) (expected.endpoints hole))
    (guarded : (candidate.endpoints hole).guarded) (distinct : (candidate.endpoints hole).distinctLabels)
    (valid : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (sameTypes : ∀ role, role ≠ hole → candidate.endpoints role = expected.endpoints role)
    (queues : candidate.queues = expected.queues)
    (live : Cfsm.Live Configuration.step Configuration.queues Waiting expected) :
    Cfsm.Live Configuration.step Configuration.queues Waiting candidate :=
  Configuration.live_of_async_subtype_with Local.observes_functional Local.observes_step_iff
    subtype (Local.validated_observations guarded distinct)
    (fun role => ⟨Local.validated_observations (valid role).1 (valid role).2.1,
      Global.peersDistinct_transition (valid role).2.2⟩) sameTypes queues live

theorem Configuration.live_of_async_subtypes [DecidableEq Label] {candidate expected : Types}
    (subtypes : ∀ role, AsyncSub Local.observes Local.observes (candidate.endpoints role) (expected.endpoints role))
    (validCandidate : ∀ role, (candidate.endpoints role).guarded ∧ (candidate.endpoints role).distinctLabels ∧
      Global.peersDistinct role (candidate.endpoints role))
    (validExpected : ∀ role, (expected.endpoints role).guarded ∧ (expected.endpoints role).distinctLabels ∧
      Global.peersDistinct role (expected.endpoints role))
    (queues : candidate.queues = expected.queues)
    (live : Cfsm.Live Configuration.step Configuration.queues Waiting expected) :
    Cfsm.Live Configuration.step Configuration.queues Waiting candidate :=
  Configuration.live_of_async_subtypes_with Local.observes_functional Local.observes_step_iff
    subtypes
    (fun role => ⟨Local.validated_observations (validCandidate role).1 (validCandidate role).2.1,
      Global.peersDistinct_transition (validCandidate role).2.2⟩)
    (fun role => ⟨Local.validated_observations (validExpected role).1 (validExpected role).2.1,
      Global.peersDistinct_transition (validExpected role).2.2⟩) queues live


end Mpst.Scoped.Async
