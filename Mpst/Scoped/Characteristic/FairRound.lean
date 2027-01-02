import Mpst.Scoped.Async.Execution.FairRendezvous
import Mpst.Scoped.Characteristic.Rounds
import Mpst.Scoped.Characteristic.Projection

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}
local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "Comm" => Communication (Fin n) Label SortName
local notation "Fifo" => Async.FifoEvent n Label SortName
local notation "Exec" => Cfsm.Execution (Async.Configuration.step (n := n) (Label := Label) (SortName := SortName))

/-- Every role performs an action during each nonterminal characteristic round. -/
theorem characteristic_round_participation (hole : Fin n) (direction : Direction) (peer : Fin n)
    (different : hole ≠ peer) (label : Label) (sorts : List SortName) (role : Fin n) :
    ∃ event ∈ Async.rendezvousTrace (roundTrace hole direction peer different label sorts), event.subject = role := by
  let front : Comm := characteristicAction hole direction peer different label sorts
  have sends (message : Comm) (member : message ∈ roundTrace hole direction peer different label sorts) :
      ∃ event ∈ Async.rendezvousTrace (roundTrace hole direction peer different label sorts),
        (event : Fifo).subject = message.sender :=
    ⟨(Async.Event.toCfsm ⟨.send, message⟩), List.mem_flatMap.mpr ⟨message, member, List.mem_cons_self⟩, rfl⟩
  have receives (message : Comm) (member : message ∈ roundTrace hole direction peer different label sorts) :
      ∃ event ∈ Async.rendezvousTrace (roundTrace hole direction peer different label sorts),
        (event : Fifo).subject = message.receiver :=
    ⟨(Async.Event.toCfsm ⟨.receive, message⟩), List.mem_flatMap.mpr
      ⟨message, member, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩
  have head : front ∈ roundTrace hole direction peer different label sorts := List.mem_cons_self
  by_cases isHole : role = hole
  · subst role
    cases direction with
    | send => exact sends front head
    | receive => exact receives front head
  by_cases isActive : role = peer
  · subst role
    cases direction with
    | send => exact receives front head
    | receive => exact sends front head
  obtain ⟨channel, present, endsAt⟩ := relayRing_visits isHole isActive
  subst role
  exact receives (relayMessage label channel) (List.mem_cons_of_mem _ (List.mem_map_of_mem present))

private theorem reflect_round_branch {hole active : Fin n} {label : Label} {sorts : List SortName}
    {first : L} {rest : Branches (Direction × Fin n) Label SortName 0}
    {lowered : G} {tail : Branches (Channel (Fin n)) Label SortName 0}
    {action : Comm} {picked : G}
    (built : characteristic hole first = some lowered)
    (elseBuilt : characteristicAlternatives hole (relayRing hole active) rest = some tail)
    (chosen : (Branches.cons label sorts (relay (relayRing hole active) label lowered) tail).Selects
      action.label action.payloads picked) :
    ∃ next globalNext, (Branches.cons label sorts first rest).Selects action.label action.payloads next ∧
      characteristic hole next = some globalNext ∧ picked = relay (relayRing hole active) action.label globalNext := by
  generalize labelEq : action.label = a at chosen ⊢
  generalize payloadEq : action.payloads = b at chosen ⊢
  cases chosen with
  | here => exact ⟨first, lowered, .here, built, rfl⟩
  | there inTail =>
    obtain ⟨next, globalNext, localBranch, encoded, result⟩ :=
      characteristicAlternatives_reflects hole (relayRing hole active) elseBuilt inTail
    exact ⟨next, globalNext, .there localBranch, encoded, result⟩

/-- A characteristic round can be scheduled at the front of any fair run.
The initially chosen label is used throughout its relay ring, and the
result is again a characteristic projection of the selected local continuation. -/
theorem fair_characteristic_round {run : Exec} {hole peer : Fin n} {source : L} {global : G}
    {direction : Direction} {label : Label} {sorts : List SortName} {first : L}
    {rest : Branches (Direction × Fin n) Label SortName 0}
    (exposed : Local.Exposes source (.branch (direction, peer) label sorts first rest))
    (encoded : characteristic hole source = some global)
    (projected : Async.HalfProjectsConfiguration (Async.initial global) (run.states 0)) (fair : run.Fair) :
    ∃ (ordered : Exec) (next : L) (continuation : G)
      (different : hole ≠ peer) (picked : Label) (payload : List SortName),
      let trace := Async.rendezvousTrace (roundTrace hole direction peer different picked payload)
      ordered.states 0 = run.states 0 ∧ ordered.Fair ∧ Async.Reschedules ordered run ∧
      Local.Step direction peer picked payload source next ∧
      characteristic hole next = some continuation ∧
      ordered.traceBefore trace.length = trace ∧
      Async.HalfProjectsConfiguration (Async.initial continuation) (ordered.states trace.length) := by
  obtain ⟨head, headEncoded, headExposed⟩ := characteristic_exposes exposed encoded
  by_cases different : hole ≠ peer
  · cases firstBuilt : characteristic hole first with
    | none => simp [characteristic, different, firstBuilt] at headEncoded
    | some lowered =>
      cases restBuilt : characteristicAlternatives hole (relayRing hole peer) rest with
      | none => simp [characteristic, different, firstBuilt, restBuilt] at headEncoded
      | some tail =>
        simp [characteristic, different, firstBuilt, restBuilt] at headEncoded
        subst head
        obtain ⟨opened, action, selected, starts, openedFair, notices, sender, receiver, chosen,
          sent, received, afterPair⟩ := Async.fair_rendezvous_at_head headExposed projected fair
        obtain ⟨next, continuation, original, nextEncoded, rfl⟩ := reflect_round_branch firstBuilt restBuilt chosen
        let tailRun := opened.suffix 2
        obtain ⟨following, startsFollowing, followingFair, reorderedTail, relayTrace, afterRelay⟩ :=
          Async.fair_relay (run := tailRun) (relayRing hole peer) action.label afterPair (openedFair.suffix 2)
        have firstTrace := Async.trace_before_rendezvous sent received
        obtain ⟨ordered, begins, orderedFair, beforeTail, tailAgrees, schedule⟩ :=
          Async.reschedule_suffix reorderedTail startsFollowing followingFair (by rw [firstTrace]; rfl)
        let relayTraceEvents := Async.rendezvousTrace ((relayRing hole peer).map
          (relayMessage (SortName := SortName) action.label))
        let trace := Async.rendezvousTrace (roundTrace hole direction peer different action.label action.payloads)
        have firstAction : characteristicAction hole direction peer different action.label action.payloads = action := by
          obtain ⟨activeSender, activeReceiver, channelDifferent, chosenLabel, chosenSorts⟩ := action
          cases direction <;> cases sender <;> cases receiver <;> rfl
        have full : trace = Async.rendezvousTrace [action] ++ relayTraceEvents := by
          simp [trace, roundTrace, firstAction, Async.rendezvousTrace, relayTraceEvents]
        have length : trace.length = 2 + relayTraceEvents.length := by rw [full, List.length_append]; rfl
        refine ⟨ordered, next, continuation, different, action.label, action.payloads,
          begins.trans starts, orderedFair, schedule.trans notices,
          Local.Exposes.step exposed (.select original), nextEncoded, ?_, ?_⟩
        · change ordered.traceBefore trace.length = trace
          rw [length, Cfsm.Execution.traceBefore_add ordered 2 relayTraceEvents.length, beforeTail,
            firstTrace, tailAgrees, relayTrace, full]
        · change Async.HalfProjectsConfiguration _ (ordered.states trace.length)
          rw [length]
          have atEnd := congrArg (fun run : Exec => run.states relayTraceEvents.length) tailAgrees
          exact atEnd.symm ▸ afterRelay
  · simp [characteristic, different] at headEncoded

end Mpst.Scoped.Global
