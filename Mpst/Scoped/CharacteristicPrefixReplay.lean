import Mpst.Scoped.CharacteristicFiniteReplay
import Mpst.Scoped.AsyncRoundProgress

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Async.Endpoint n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))
local notation "LocalAct" => LocalAction (Fin n) Label SortName
private abbrev Waits (state : Async.Configuration n Label SortName) (channel : Cfsm.Channel n) : Prop :=
  Local.Ready (state.endpoints channel.receiver) .receive channel.sender

/-- A finitely rescheduled execution, cut immediately after a sequence of
complete tester rounds. Its peers are characteristic for the residual tester. -/
structure CharacteristicPrefix (hole : Fin n) (tester : L) (run : Exec) where
  ordered : Exec
  cut : Nat
  tested : List LocalAct
  residual : L
  starts : ordered.states 0 = run.states 0
  fair : ordered.Fair
  reschedules : Async.Reschedules ordered run
  slots : (ordered.traceBefore cut).length = cut
  contacts : contactTrace hole (ordered.traceBefore cut) = tested
  path : Run localStep tested tester residual
  distinct : peersDistinct hole residual
  projected : CharacteristicPeers hole residual (ordered.states cut).endpoints
  empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
    (ordered.states cut).queues channel = []

/-- A new round preserves the entire previous FIFO event prefix and records
exactly one additional tester action. -/
structure CharacteristicPrefix.Extends {hole : Fin n} {tester : L} {run : Exec}
    (prior later : CharacteristicPrefix hole tester run) (action : LocalAct) : Prop where
  grows : prior.cut < later.cut
  keeps : later.ordered.traceBefore prior.cut = prior.ordered.traceBefore prior.cut
  adds : later.tested = prior.tested ++ [action]
  step : localStep action prior.residual later.residual
  peersAdvance : ∀ role, role ≠ hole →
    (Async.endpointTrace role (prior.ordered.traceBefore prior.cut)).length <
      (Async.endpointTrace role (later.ordered.traceBefore later.cut)).length

private theorem CharacteristicPrefix.extend {hole active : Fin n} {tester : L} {run : Exec}
    (prior : CharacteristicPrefix hole tester run)
    {direction : Direction} {first : Local.Alternative Label SortName L}
    {rest : List (Local.Alternative Label SortName L)}
    (observed : Local.observes prior.residual (.choice direction active first rest))
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (live : run.Live Async.Configuration.queues Waits) :
    ∃ next : CharacteristicPrefix hole tester run, ∃ label sorts, prior.Extends next (direction, active, label, sorts) := by
  have tailUnique (role : Fin n) (away : role ≠ hole) :
      Local.Unambiguous ((prior.ordered.states prior.cut).endpoints role) :=
    Async.Configuration.unambiguous_after_run (prior.ordered.traceBefore_runs prior.cut)
      role (prior.starts.symm ▸ unique role away)
  obtain ⟨front, stop, residual, label, sorts, starts, fairFront, replays, positive, slots,
    step, contact, projected, empty, peersAdvance⟩ :=
    characteristic_contact_prefix (run := prior.ordered.suffix prior.cut)
      prior.distinct observed prior.projected prior.empty tailUnique (prior.fair.suffix prior.cut)
      ((prior.reschedules.live live).suffix prior.cut)
  obtain ⟨ordered, begins, fair, before, suffix, reschedules⟩ :=
    Async.reschedule_suffix replays starts fairFront prior.slots
  have atEnd : ordered.states (prior.cut + stop) = front.states stop :=
    congrArg (fun e : Exec => e.states stop) suffix
  have after : ordered.traceBefore (prior.cut + stop) =
      prior.ordered.traceBefore prior.cut ++ front.traceBefore stop := by
    rw [Cfsm.Execution.traceBefore_add, before, suffix]
  let action : LocalAct := (direction, active, label, sorts)
  have newSlots : (ordered.traceBefore (prior.cut + stop)).length = prior.cut + stop := by
    rw [after, List.length_append, prior.slots, slots]
  have newContacts : contactTrace hole (ordered.traceBefore (prior.cut + stop)) = prior.tested ++ [action] := by
    rw [after]
    simp only [contactTrace, List.filterMap_append]
    change contactTrace hole (prior.ordered.traceBefore prior.cut) ++ contactTrace hole (front.traceBefore stop) = _
    rw [prior.contacts, contact]
  let next : CharacteristicPrefix hole tester run :=
    ⟨ordered, prior.cut + stop, prior.tested ++ [action], residual, begins.trans prior.starts, fair,
      reschedules.trans prior.reschedules, newSlots, newContacts, prior.path.append (.cons step .empty),
      (peersDistinct_step prior.distinct step).2, atEnd.symm ▸ projected, atEnd.symm ▸ empty⟩
  refine ⟨next, label, sorts, ?_⟩
  refine ⟨by change prior.cut < prior.cut + stop; omega, before, rfl, step, ?_⟩
  intro role outside
  obtain ⟨event, present, subject⟩ := peersAdvance role outside
  have nonempty := Async.endpointTrace_nonempty_of_member present subject
  change _ < (Async.endpointTrace role (ordered.traceBefore (prior.cut + stop))).length
  rw [after, Async.endpointTrace_append, List.length_append]
  omega

/-- All finite prefixes of one tester path can be normalized coherently in
a live replacement run, including along recursive visits. A terminating
tester keeps its final prefix at every later index. -/
theorem exists_characteristic_contact_prefixes [DecidableEq Label] {hole : Fin n} {tester : L} {run : Exec}
    (guarded : tester.guarded) (labels : tester.distinctLabels) (distinct : peersDistinct hole tester)
    (projected : CharacteristicPeers hole tester (run.states 0).endpoints)
    (empty : ∀ channel : Cfsm.Channel n, channel.sender ≠ hole → channel.receiver ≠ hole →
      (run.states 0).queues channel = [])
    (unique : ∀ role, role ≠ hole → Local.Unambiguous ((run.states 0).endpoints role))
    (fair : run.Fair) (live : run.Live Async.Configuration.queues Waits) :
    ∃ prefixes : Nat → CharacteristicPrefix hole tester run,
      (prefixes 0).ordered = run ∧ (prefixes 0).cut = 0 ∧
      (prefixes 0).tested = [] ∧ (prefixes 0).residual = tester ∧
      ∀ i, (Local.observes (prefixes i).residual .end ∧ prefixes (i + 1) = prefixes i) ∨
        ∃ action, (prefixes i).Extends (prefixes (i + 1)) action := by
  classical
  obtain ⟨invariant, initial, observes⟩ := Local.validated_observations guarded labels
  let State := {cursor : CharacteristicPrefix hole tester run // invariant cursor.residual}
  let ready (current next : State) :=
    (Local.observes current.val.residual .end ∧ next.val = current.val) ∨
      ∃ action, current.val.Extends next.val action
  have advances (current : State) : ∃ next : State, ready current next := by
    obtain ⟨head, observed, _, closed⟩ := observes _ current.property
    cases head with
    | «end» => exact ⟨current, .inl ⟨observed, rfl⟩⟩
    | choice direction peer first rest =>
      obtain ⟨next, label, sorts, extension⟩ := current.val.extend observed unique live
      obtain ⟨_, recorded, took⟩ := Local.observes_step_iff.mpr extension.step
      rw [Local.observes_functional recorded observed] at took
      cases took with
      | choose present =>
        exact ⟨⟨next, closed _ present⟩, .inr ⟨(direction, peer, label, sorts), extension⟩⟩
  let seed : State :=
    ⟨⟨run, 0, [], tester, rfl, fair, Async.Reschedules.refl run, rfl, rfl, .empty, distinct, projected, empty⟩, initial⟩
  let prefixes (i : Nat) : State := Nat.rec seed (fun _ current => (advances current).choose) i
  exact ⟨fun i => (prefixes i).val, rfl, rfl, rfl, rfl, fun i => (advances (prefixes i)).choose_spec⟩

/-- In an unending chain of normalized rounds, the prefix at round
index `time` already covers every non-hole action before `time` in the
original execution, in each participant's original order. -/
theorem CharacteristicPrefix.peer_trace_cofinal {hole : Fin n} {tester : L} {run : Exec}
    (prefixes : Nat → CharacteristicPrefix hole tester run)
    (progress : ∀ i, ∃ action, (prefixes i).Extends (prefixes (i + 1)) action) (time : Nat)
    (role : Fin n) (outside : role ≠ hole) :
    Async.endpointTrace role (run.traceBefore time) <+:
      Async.endpointTrace role ((prefixes time).ordered.traceBefore (prefixes time).cut) := by
  have enough (i : Nat) :
      i ≤ (Async.endpointTrace role ((prefixes i).ordered.traceBefore (prefixes i).cut)).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨_, extension⟩ := progress i
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (extension.peersAdvance role outside))
  have before : (Async.endpointTrace role (run.traceBefore time)).length ≤ time :=
    Nat.le_trans (List.length_filterMap_le _ _) (run.traceBefore_length_le time)
  exact (prefixes time).reschedules.symm.role_prefix role (Nat.le_trans before (enough time))

/-- A coherent chain of rounds identifies one maximal tester path. All
recorded contact prefixes are prefixes of that same path. -/
theorem CharacteristicPrefix.exists_contact_path {hole : Fin n} {tester : L} {run : Exec}
    (prefixes : Nat → CharacteristicPrefix hole tester run) (initial : (prefixes 0).tested = [])
    (progress : ∀ i, (Local.observes (prefixes i).residual .end ∧ prefixes (i + 1) = prefixes i) ∨
      ∃ action, (prefixes i).Extends (prefixes (i + 1)) action) :
    ∃ path, Local.Async.Follows Local.observes (prefixes 0).residual path ∧
      ∀ i, ∃ tail, path = Local.Async.Path.prepend ((prefixes i).tested.map LocalAction.toAsyncAction) tail := by
  classical
  let continues i := ∃ action, (prefixes i).Extends (prefixes (i + 1)) action
  have terminal i (ended : Local.observes (prefixes i).residual .end) : ¬ continues i := by
    rintro ⟨action, extension⟩
    obtain ⟨_, observed, atHead⟩ := Local.observes_step_iff.mpr extension.step
    rw [Local.observes_functional observed ended] at atHead
    cases atHead
  let advance (i : Nat) : Option (Local.Async.Action (Fin n) Label SortName × Nat) :=
    if next : continues i then some (next.choose.toAsyncAction, i + 1) else none
  have legal (i : Nat) : match advance i with
      | none => Local.observes (prefixes i).residual .end
      | some (action, next) => Local.ObservedStep Local.observes
          action.direction action.peer action.label action.sorts (prefixes i).residual (prefixes next).residual := by
    by_cases yes : continues i
    · simpa [advance, yes, LocalAction.toAsyncAction] using Local.observes_step_iff.mpr yes.choose_spec.step
    · simpa [advance, yes] using ((progress i).resolve_right yes).1
  let suffix := Local.Async.Path.unfold advance
  refine ⟨suffix 0, ?_, ?_⟩
  · apply Local.Async.Follows.of_unfold (observe := Local.observes) advance (fun i => (prefixes i).residual) _ 0
    intro i
    cases moved : advance i <;> simpa only [moved] using legal i
  · have cut (i : Nat) : suffix 0 =
        Local.Async.Path.prepend ((prefixes i).tested.map LocalAction.toAsyncAction) (suffix i) := by
      induction i with
      | zero => simp [initial]
      | succ i ih =>
        by_cases yes : continues i
        · have moves : advance i = some (yes.choose.toAsyncAction, i + 1) := by simp [advance, yes]
          have head : (suffix i).atIndex 0 = some yes.choose.toAsyncAction := by
            simp [suffix, moves]
          have remains : (suffix i).tail = suffix (i + 1) := Local.Async.Path.unfold_tail moves
          rw [ih, yes.choose_spec.adds, List.map_append, Local.Async.Path.prepend_append,
            Local.Async.Path.eq_cons head, remains]
          rfl
        · obtain ⟨ended, same⟩ := (progress i).resolve_right yes
          have nextEnded : Local.observes (prefixes (i + 1)).residual .end := same.symm ▸ ended
          have noNext := terminal (i + 1) nextEnded
          have oldEnd : suffix i = .end := Local.Async.Path.eq_end (by simp [suffix, advance, yes])
          have newEnd : suffix (i + 1) = .end := Local.Async.Path.eq_end (by simp [suffix, advance, noNext])
          rw [oldEnd] at ih
          rw [newEnd, same]
          exact ih
    exact fun i => ⟨suffix i, cut i⟩

end Mpst.Scoped.Global
