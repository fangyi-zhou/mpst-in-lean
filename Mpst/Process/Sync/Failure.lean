import Mpst.Process.Sync.Characteristic
import Mpst.Scoped.Characteristic.Boundary

namespace Mpst.Process.Sync

open Scoped.Local (Alternative Head)
open Scoped (Global)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "Ts" => Scoped.Async.Endpoints n Label SortName
local notation "H" => Head (Fin n) Label SortName L
local notation "G" => Scoped.Global (Fin n) Label SortName 0

private theorem move_at_head {type next : L} {head : H} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName} (viewed : Scoped.Local.observes type head)
    (move : Scoped.Local.Step direction peer label sorts type next) :
    Head.Step direction peer label sorts head next := by
  obtain ⟨_, other, action⟩ := Scoped.Local.observes_step_iff.mpr move
  exact Scoped.Local.observes_functional other viewed ▸ action

private theorem move_guard {type next : L} {head : H} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName} (viewed : Scoped.Local.observes type head)
    (move : Scoped.Local.Step direction peer label sorts type next) :
    head.action = some (direction, peer) := by
  cases move_at_head viewed move
  rfl

private theorem selected_signature {type next : L} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName} {first : Alternative Label SortName L}
    {rest : List (Alternative Label SortName L)}
    (viewed : Scoped.Local.observes type (.choice direction peer first rest))
    (move : Scoped.Local.Step direction peer label sorts type next) :
    (label, sorts) ∈ (first :: rest).map Global.signature := by
  cases move_at_head viewed move with
  | choose found => exact List.mem_map.mpr ⟨_, found, rfl⟩

private theorem head_not_done {type : L} {direction : Direction} {peer : Fin n}
    {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    (viewed : Scoped.Local.observes type (.choice direction peer first rest)) :
    ¬ Scoped.Local.Exposes type .end := by
  intro finished
  have observed : Scoped.Local.observes type .end := ⟨_, finished, rfl⟩
  cases Scoped.Local.observes_functional viewed observed

private structure RoundPeers (hole peer : Fin n) (direction : Direction)
    (signatures : List (Label × List SortName)) (types : Ts) : Prop where
  distinct : hole ≠ peer
  active : ∃ first rest,
    Scoped.Local.observes (types peer) (.choice (Global.opposite direction) hole first rest) ∧
      (first :: rest).map Global.signature = signatures
  passive : ∀ role, role ≠ hole → role ≠ peer →
    ∃ sender first rest, sender ≠ hole ∧ Scoped.Local.observes (types role) (.choice .receive sender first rest)

private theorem characteristic_round_peers {hole peer : Fin n} {direction : Direction}
    {source : L} {types : Ts} {global : G}
    {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    (encoded : Global.characteristic hole source = some global)
    (projected : ∀ role, Global.characteristicEndpoint hole role source = some (types role))
    (observed : Scoped.Local.observes source (.choice direction peer first rest)) :
    RoundPeers hole peer direction ((first :: rest).map Global.signature) types := by
  have stepEnabled : Scoped.Local.Step direction peer first.label first.sorts source first.next :=
    Scoped.Local.observes_step_iff.mp ⟨_, observed, .choose List.mem_cons_self⟩
  obtain ⟨distinct, _, _, _⟩ := Global.characteristic_step hole stepEnabled encoded
  have p (role : Fin n) : Global.characteristicPeer hole role source = some (types role) := by
    rw [← Global.characteristicEndpoint_agrees (role := role) encoded]
    exact projected role
  refine ⟨distinct, ?_, ?_⟩
  · have plan : Global.characteristicPeerChoice hole peer peer direction =
        some ((Global.opposite direction, hole), true, Global.relayRing hole peer) := by
      simp [Global.characteristicPeerChoice, distinct.symm]
    obtain ⟨first, rest, view, exactMenu⟩ := Global.characteristicPeer_choice_head observed (p peer) plan
    exact ⟨first, rest, view, exactMenu⟩
  · intro role outside waiting
    obtain ⟨sender, remaining, front⟩ := Global.relayRing_first_receive outside waiting
    have plan : Global.characteristicPeerChoice hole role peer direction =
        some ((.receive, sender), false, remaining) := by
      simp [Global.characteristicPeerChoice, outside, waiting, front]
    obtain ⟨first, rest, view, _⟩ := Global.characteristicPeer_choice_head observed (p role) plan
    exact ⟨sender, first, rest, Global.relayRing_sender_away distinct.symm front, view⟩

private theorem RoundPeers.must_rendezvous_at_hole {hole peer : Fin n} {direction : Direction}
    {signatures : List (Label × List SortName)} {types : Ts} {candidate : L}
    {action : TypeAction n Label SortName} {next : Ts}
    (peers : RoundPeers hole peer direction signatures types)
    (move : typeStep action (replaceEndpoint types hole candidate) next) :
    (action.1.sender = hole ∧ action.1.receiver = peer ∧ direction = .send) ∨
    (action.1.sender = peer ∧ action.1.receiver = hole ∧ direction = .receive) := by
  rcases action with ⟨channel, label, sorts⟩
  obtain ⟨_, _, active, _⟩ := peers.active
  by_cases sendsAtHole : channel.sender = hole
  · have receivesOutside : channel.receiver ≠ hole := fun same => channel.distinct (sendsAtHole.trans same.symm)
    have received : Scoped.Local.Step .receive channel.sender label sorts (types channel.receiver)
        (next channel.receiver) := by simpa only [replaceEndpoint, ite_eq_right receivesOutside] using move.receive
    have atPeer : channel.receiver = peer := by
      by_cases same : channel.receiver = peer
      · exact same
      · obtain ⟨sender, first, rest, different, observed⟩ :=
          peers.passive channel.receiver receivesOutside same
        have fixed := move_guard observed received
        exact (different ((Prod.mk.inj (Option.some.inj fixed)).2.trans sendsAtHole)).elim
    have receivedAtPeer := atPeer ▸ received
    have fixed := move_guard active receivedAtPeer
    have correct : direction = .send := by
      cases direction with
      | send => rfl
      | receive => cases fixed
    exact .inl ⟨sendsAtHole, atPeer, correct⟩
  · have sent : Scoped.Local.Step .send channel.receiver label sorts (types channel.sender)
        (next channel.sender) := by simpa only [replaceEndpoint, ite_eq_right sendsAtHole] using move.send
    have atPeer : channel.sender = peer := by
      by_cases same : channel.sender = peer
      · exact same
      · obtain ⟨_, _, _, _, observed⟩ := peers.passive channel.sender sendsAtHole same
        cases move_guard observed sent
    have fixed := move_guard active (atPeer ▸ sent)
    have atHole : channel.receiver = hole := (Prod.mk.inj (Option.some.inj fixed)).2.symm
    have correct : direction = .receive := by
      cases direction with
      | send => cases fixed
      | receive => rfl
    exact .inr ⟨atPeer, atHole, correct⟩

private theorem RoundPeers.not_successful {hole peer : Fin n} {direction : Direction}
    {signatures : List (Label × List SortName)} {types : Ts} {candidate : L} {programs : Programs n Label Value}
    (peers : RoundPeers hole peer direction signatures types)
    (typed : AllTyped programs (replaceEndpoint types hole candidate)) :
    ¬ Successful programs := by
  intro done
  obtain ⟨_, _, observed, _⟩ := peers.active
  have peerTyped : Typed (programs peer) (types peer) := by
    simpa only [replaceEndpoint, ite_eq_right peers.distinct.symm] using typed peer
  exact head_not_done observed ((done peer).exposes_end peerTyped)

private def DeadlockingFill (hole : Fin n) (types : Ts) (candidate : L) : Prop :=
  ∃ programs : Programs n Label Value,
    AllTyped programs (replaceEndpoint types hole candidate) ∧ ¬ Successful programs ∧
      ∀ action after, ¬ step action programs after

private theorem default_fill_typed (defaultValue : ∀ sort, Value sort) (types : Ts) :
    AllTyped (fun role => characteristic defaultValue (types role)) types :=
  fun role => characteristic_typed defaultValue (types role)

private theorem stopped_expected_deadlock (defaultValue : ∀ sort, Value sort)
    {hole : Fin n} {expected candidate : L} {global : G} {types : Ts} {head : H}
    (encoded : Global.characteristic hole expected = some global)
    (projected : ∀ role, Global.characteristicEndpoint hole role expected = some (types role))
    (done : Scoped.Local.observes expected .end) (active : Scoped.Local.observes candidate head)
    (different : head.action ≠ none) :
    DeadlockingFill (Value := Value) hole types candidate := by
  let programs := fun role => characteristic defaultValue (replaceEndpoint types hole candidate role)
  have typed := default_fill_typed defaultValue (replaceEndpoint types hole candidate)
  refine ⟨programs, typed, ?_, ?_⟩
  · intro success
    have atHole : Typed (programs hole) candidate := by
      simpa only [programs, replaceEndpoint, ite_true] using typed hole
    have alsoEnd : Scoped.Local.observes candidate .end := ⟨_, (success hole).exposes_end atHole, rfl⟩
    exact different (congrArg Head.action (Scoped.Local.observes_functional active alsoEnd))
  · intro action after moved
    obtain ⟨_, typeMove, _⟩ := step_preservation moved typed
    have peerEnd (role : Fin n) (outside : role ≠ hole) :
        Scoped.Local.observes (replaceEndpoint types hole candidate role) .end := by
      have projection := projected role
      rw [Global.characteristicEndpoint_agrees (role := role) encoded] at projection
      simpa only [replaceEndpoint, ite_eq_right outside] using Global.characteristicPeer_end_head done projection
    by_cases atHole : action.1.sender = hole
    · have other : action.1.receiver ≠ hole := fun same => action.1.distinct (atHole.trans same.symm)
      cases move_guard (peerEnd action.1.receiver other) typeMove.receive
    · cases move_guard (peerEnd action.1.sender atHole) typeMove.send

private theorem wrong_guard_deadlock (defaultValue : ∀ sort, Value sort)
    {hole peer : Fin n} {candidate : L} {types : Ts} {direction : Direction}
    {signatures : List (Label × List SortName)} {head : H}
    (peers : RoundPeers hole peer direction signatures types)
    (observed : Scoped.Local.observes candidate head) (wrong : head.action ≠ some (direction, peer)) :
    DeadlockingFill (Value := Value) hole types candidate := by
  let programs := fun role => characteristic defaultValue (replaceEndpoint types hole candidate role)
  have typed := default_fill_typed defaultValue (replaceEndpoint types hole candidate)
  refine ⟨programs, typed, peers.not_successful typed, ?_⟩
  intro action after moved
  obtain ⟨_, typeMove, _⟩ := step_preservation moved typed
  rcases action with ⟨channel, message⟩
  rcases peers.must_rendezvous_at_hole typeMove with
    ⟨sender, receiver, rfl⟩ | ⟨sender, receiver, rfl⟩
  · have sent : Scoped.Local.Step .send channel.receiver message.label message.sorts
        (replaceEndpoint types hole candidate channel.sender) _ := typeMove.send
    change channel.sender = hole at sender
    change channel.receiver = peer at receiver
    rw [sender, replaceEndpoint, ite_eq_left rfl, receiver] at sent
    exact wrong (move_guard observed sent)
  · have received : Scoped.Local.Step .receive channel.sender message.label message.sorts
        (replaceEndpoint types hole candidate channel.receiver) _ := typeMove.receive
    change channel.receiver = hole at receiver
    change channel.sender = peer at sender
    rw [receiver, replaceEndpoint, ite_eq_left rfl, sender] at received
    exact wrong (move_guard observed received)

private theorem selected_sender (defaultValue : ∀ sort, Value sort) {types : Ts}
    {sender peer : Fin n} {message : Message Label Value} {after : L}
    (move : Scoped.Local.Step .send peer message.label message.sorts (types sender) after) :
    ∃ programs : Programs n Label Value, AllTyped programs types ∧
      ∃ next, Step peer message .send (programs sender) next := by
  obtain ⟨program, typed, chosen⟩ :=
    realize_step defaultValue (characteristic_typed defaultValue after) (move := move)
  let programs : Programs n Label Value := fun role =>
    if role = sender then program else characteristic defaultValue (types role)
  refine ⟨programs, ?_, characteristic defaultValue after, ?_⟩
  · intro role
    by_cases here : role = sender
    · subst role
      simpa only [programs, ite_true] using typed
    · simp only [programs, ite_eq_right here]
      exact characteristic_typed defaultValue _
  · simpa only [programs, ite_true] using chosen

private theorem step_of_signature {type : L} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName} {first : Alternative Label SortName L}
    {rest : List (Alternative Label SortName L)}
    (observed : Scoped.Local.observes type (.choice direction peer first rest))
    (present : (label, sorts) ∈ (first :: rest).map Global.signature) :
    ∃ next, Scoped.Local.Step direction peer label sorts type next := by
  obtain ⟨⟨tag, payload, next⟩, member, same⟩ := List.mem_map.mp present
  change (tag, payload) = (label, sorts) at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨next, Scoped.Local.observes_step_iff.mp ⟨_, observed, .choose member⟩⟩

private theorem unexpected_send_deadlock (defaultValue : ∀ sort, Value sort)
    {hole peer : Fin n} {candidate afterCandidate : L} {types : Ts}
    {signatures : List (Label × List SortName)} {label : Label} {sorts : List SortName}
    (peers : RoundPeers hole peer .send signatures types)
    (tested : Scoped.Local.Step .send peer label sorts candidate afterCandidate)
    (absent : (label, sorts) ∉ signatures) :
    DeadlockingFill (Value := Value) hole types candidate := by
  let message : Message Label Value := ⟨label, sorts, defaultPayload defaultValue sorts⟩
  have ready : Scoped.Local.Step .send peer message.label message.sorts
      (replaceEndpoint types hole candidate hole) afterCandidate := by
    simpa only [replaceEndpoint, ite_true] using tested
  obtain ⟨programs, typed, _, selected⟩ :=
    selected_sender defaultValue (message := message) (sender := hole) ready
  refine ⟨programs, typed, peers.not_successful typed, ?_⟩
  intro action after moved
  obtain ⟨configs, typeMove, _⟩ := step_preservation moved typed
  rcases action with ⟨channel, sentMessage⟩
  rcases peers.must_rendezvous_at_hole typeMove with
    ⟨sender, receiver, _⟩ | ⟨_, _, impossible⟩
  · change channel.sender = hole at sender
    change channel.receiver = peer at receiver
    have sent : Step channel.receiver sentMessage .send
        (programs channel.sender) (after channel.sender) := moved.send
    rw [sender] at sent
    have equal := (selected.send_only rfl sent).2.2
    have recv : Scoped.Local.Step .receive channel.sender sentMessage.label sentMessage.sorts
        (replaceEndpoint types hole candidate channel.receiver) (configs channel.receiver) := typeMove.receive
    rw [sender, receiver, equal, replaceEndpoint, ite_eq_right peers.distinct.symm] at recv
    obtain ⟨_, _, observed, exactMenu⟩ := peers.active
    have present := selected_signature observed recv
    rw [exactMenu] at present
    exact absent present
  · cases impossible

private theorem missing_receive_deadlock (defaultValue : ∀ sort, Value sort)
    {hole peer : Fin n} {candidate : L} {types : Ts}
    {signatures : List (Label × List SortName)} {label : Label} {sorts : List SortName}
    {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    (peers : RoundPeers hole peer .receive signatures types)
    (observed : Scoped.Local.observes candidate (.choice .receive peer first rest))
    (present : (label, sorts) ∈ signatures)
    (absent : (label, sorts) ∉ (first :: rest).map Global.signature) :
    DeadlockingFill (Value := Value) hole types candidate := by
  let message : Message Label Value := ⟨label, sorts, defaultPayload defaultValue sorts⟩
  obtain ⟨_, _, active, exactMenu⟩ := peers.active
  obtain ⟨peerNext, permitted⟩ := step_of_signature active (exactMenu.symm ▸ present)
  have ready : Scoped.Local.Step .send hole message.label message.sorts
      (replaceEndpoint types hole candidate peer) peerNext := by
    simpa only [Global.opposite, replaceEndpoint, ite_eq_right peers.distinct.symm] using permitted
  obtain ⟨programs, typed, _, selected⟩ :=
    selected_sender defaultValue (message := message) (sender := peer) ready
  refine ⟨programs, typed, peers.not_successful typed, ?_⟩
  intro action after moved
  obtain ⟨configs, typeMove, _⟩ := step_preservation moved typed
  rcases action with ⟨channel, sentMessage⟩
  rcases peers.must_rendezvous_at_hole typeMove with
    ⟨_, _, impossible⟩ | ⟨sender, receiver, _⟩
  · cases impossible
  · change channel.sender = peer at sender
    change channel.receiver = hole at receiver
    have sent : Step channel.receiver sentMessage .send
        (programs channel.sender) (after channel.sender) := moved.send
    rw [sender] at sent
    have equal := (selected.send_only rfl sent).2.2
    have recv : Scoped.Local.Step .receive channel.sender sentMessage.label sentMessage.sorts
        (replaceEndpoint types hole candidate channel.receiver) (configs channel.receiver) := typeMove.receive
    rw [sender, receiver, equal, replaceEndpoint, ite_eq_left rfl] at recv
    exact absent (selected_signature observed recv)

private def FailingTrace (before : Ts) (Value : SortName → Type) : Prop :=
  ∃ (trace : List (TypeAction n Label SortName)) (after : Ts) (programs : Programs n Label Value),
    Run typeStep trace before after ∧ AllTyped programs after ∧ ¬ Successful programs ∧
      ∀ action next, ¬ step action programs next

private theorem DeadlockingFill.failing_trace {hole : Fin n} {types : Ts} {candidate : L}
    (bad : DeadlockingFill (Value := Value) hole types candidate) :
    FailingTrace (replaceEndpoint types hole candidate) Value := by
  obtain ⟨programs, typed, live, stuck⟩ := bad
  exact ⟨[], _, programs, .empty, typed, live, stuck⟩

private theorem FailingTrace.prepend {before after : Ts} {trace : List (TypeAction n Label SortName)}
    (leading : Run typeStep trace before after) (bad : FailingTrace after Value) :
    FailingTrace before Value := by
  obtain ⟨suffix, final, programs, tail, typed, live, stuck⟩ := bad
  exact ⟨trace ++ suffix, final, programs, leading.append tail, typed, live, stuck⟩

private theorem incompatible_guard_fails (defaultValue : ∀ sort, Value sort)
    {hole : Fin n} {candidate expected : L} {global : G} {types : Ts} {first last : H}
    (candidateHead : Scoped.Local.observes candidate first) (expectedHead : Scoped.Local.observes expected last)
    (different : first.action ≠ last.action)
    (encoded : Global.characteristic hole expected = some global)
    (projected : ∀ role, Global.characteristicEndpoint hole role expected = some (types role)) :
    FailingTrace (replaceEndpoint types hole candidate) Value := by
  apply DeadlockingFill.failing_trace
  cases last with
  | «end» => exact stopped_expected_deadlock defaultValue encoded projected expectedHead candidateHead different
  | choice =>
    exact wrong_guard_deadlock defaultValue (characteristic_round_peers encoded projected expectedHead)
      candidateHead different

private theorem sync_refutes_failing_trace (defaultValue : ∀ sort, Value sort) {hole : Fin n}
    {candidate expected : L} {global : G} {types : Ts}
    (refutes : Scoped.Local.SyncRefutes Scoped.Local.observes Scoped.Local.observes candidate expected)
    (encoded : Global.characteristic hole expected = some global)
    (projected : ∀ role, Global.characteristicEndpoint hole role expected = some (types role)) :
    FailingTrace (replaceEndpoint types hole candidate) Value := by
  classical
  induction refutes generalizing global types with
  | action candidateHead expectedHead different =>
    exact incompatible_guard_fails defaultValue candidateHead expectedHead different encoded projected
  | send candidateHead expectedHead tested member failures ih =>
    have actual := Scoped.Local.observes_step_iff.mp ⟨_, candidateHead, .choose member⟩
    rename_i peer first rest expectedState other more
    by_cases offered : Global.signature tested ∈ (other :: more).map Global.signature
    · obtain ⟨⟨label, sorts, target⟩, present, same⟩ := List.mem_map.mp offered
      change (label, sorts) = (tested.label, tested.sorts) at same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have expected := Scoped.Local.observes_step_iff.mp ⟨_, expectedHead, .choose present⟩
      obtain ⟨_, _, _, nextEncoded, nextProjected, leading⟩ :=
        characteristic_rendezvous_round encoded projected expected actual
      exact FailingTrace.prepend leading (ih _ present rfl rfl nextEncoded nextProjected)
    · exact (unexpected_send_deadlock defaultValue (characteristic_round_peers encoded projected expectedHead)
        actual offered).failing_trace
  | receive candidateHead expectedHead tested member failures ih =>
    have expected := Scoped.Local.observes_step_iff.mp ⟨_, expectedHead, .choose member⟩
    rename_i peer first rest expectedState other more
    by_cases accepted : Global.signature tested ∈ (first :: rest).map Global.signature
    · obtain ⟨⟨label, sorts, target⟩, present, same⟩ := List.mem_map.mp accepted
      change (label, sorts) = (tested.label, tested.sorts) at same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      have actual := Scoped.Local.observes_step_iff.mp ⟨_, candidateHead, .choose present⟩
      obtain ⟨_, _, _, nextEncoded, nextProjected, leading⟩ :=
        characteristic_rendezvous_round encoded projected expected actual
      exact FailingTrace.prepend leading (ih _ present rfl rfl nextEncoded nextProjected)
    · have present := List.mem_map_of_mem (f := Global.signature) member
      exact (missing_receive_deadlock defaultValue (characteristic_round_peers encoded projected expectedHead)
        candidateHead present accepted).failing_trace

private theorem process_run_of_type_run (defaultValue : ∀ sort, Value sort)
    {trace : List (TypeAction n Label SortName)} {before after : Ts}
    {final : Programs n Label Value} (typed : AllTyped final after)
    (path : Run typeStep trace before after) :
    ∃ (programs : Programs n Label Value) (actions : List (Action n Label Value)),
      AllTyped programs before ∧ Run step actions programs final := by
  induction path with
  | empty => exact ⟨final, [], typed, .empty⟩
  | @cons action start middle remaining finish moved _ ih =>
    obtain ⟨_, tail, middleTyped, rest⟩ := ih typed
    let call : Action n Label Value :=
      (action.1, ⟨action.2.1, action.2.2, defaultPayload defaultValue action.2.2⟩)
    obtain ⟨programs, beforeTyped, first⟩ :=
      realize_rendezvous defaultValue (action := call) middleTyped moved
    exact ⟨programs, call :: tail, beforeTyped, .cons first rest⟩

/-- A finite subtyping refutation yields a process that gets stuck in a
well-typed, safe context for the expected type. -/
theorem exists_stuck_replacement_of_refutation [DecidableEq Label]
    (defaultValue : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L} {global : G}
    (encoded : Global.characteristic hole expected = some global)
    (guarded : expected.guarded) (distinct : expected.distinctLabels)
    (refutes : Scoped.Local.SyncRefutes Scoped.Local.observes Scoped.Local.observes candidate expected) :
    ∃ (context : Context n Label Value) (program : Proc (Fin n) Label Value 0),
      context.hole = hole ∧ context.Accepts expected ∧
      Typed program candidate ∧ CanGetStuck (context.plug program) := by
  obtain ⟨types, atHole, projected, compatible⟩ :=
    Global.characteristic_configuration encoded guarded distinct
  obtain ⟨_, _, final, path, finalTyped, live, stuck⟩ :=
    sync_refutes_failing_trace defaultValue refutes encoded projected
  obtain ⟨programs, actions, typed, run⟩ := process_run_of_type_run defaultValue finalTyped path
  let context : Context n Label Value := ⟨hole, fun role _ => programs role⟩
  refine ⟨context, programs hole, rfl, ⟨types, atHole, typeSafe_of_projection compatible, ?_⟩, ?_, ?_⟩
  · intro role outside
    simpa only [context, replaceEndpoint, ite_eq_right outside] using typed role
  · simpa only [replaceEndpoint, ite_true] using typed hole
  · have plugged : context.plug (programs hole) = programs := by
      funext role
      by_cases here : role = hole
      · subst role
        simp [Context.plug, context]
      · simp [Context.plug, context, here]
    rw [plugged]
    exact ⟨actions, final, run, live, stuck⟩

/-- Synchronous subtyping is exactly safe replacement in all well-typed
multiparty contexts. Payload types are compared by equality, and each sort
has a witness value. The expected type is scoped, guarded, has unique labels
and admits characteristic encoding at the chosen participant. -/
theorem synchronous_preciseness [DecidableEq Label] (defaultValue : ∀ sort, Value sort)
    {hole : Fin n} {candidate expected : L} {global : G}
    (encoded : Global.characteristic hole expected = some global)
    (candidateGuarded : candidate.guarded) (candidateDistinct : candidate.distinctLabels)
    (expectedGuarded : expected.guarded) (expectedDistinct : expected.distinctLabels) :
    Scoped.Local.SyncSubtype candidate expected ↔
      ∀ context : Context n Label Value, context.hole = hole → context.SafeReplacementAt candidate expected := by
  constructor
  · intro subtype context _
    exact context.safeReplacementAt_of_validated_subtype subtype candidateGuarded candidateDistinct
  · intro replace
    apply Classical.byContradiction
    intro notSubtype
    have refutes := (Scoped.Local.not_syncSubtype_iff_refutes_of_validated
      candidateGuarded candidateDistinct expectedGuarded expectedDistinct).mp notSubtype
    obtain ⟨context, program, atHole, accepted, typed, stuck⟩ :=
      exists_stuck_replacement_of_refutation defaultValue encoded expectedGuarded expectedDistinct refutes
    exact replace context atHole accepted program typed stuck

/-- Preciseness for validated local types whose expected actions communicate
with another participant. -/
theorem synchronous_preciseness_of_distinct_peers [DecidableEq Label]
    (defaultValue : ∀ sort, Value sort) {hole : Fin n} {candidate expected : L}
    (expectedPeers : Global.peersDistinct hole expected)
    (candidateGuarded : candidate.guarded) (candidateDistinct : candidate.distinctLabels)
    (expectedGuarded : expected.guarded) (expectedDistinct : expected.distinctLabels) :
    Scoped.Local.SyncSubtype candidate expected ↔
      ∀ context : Context n Label Value, context.hole = hole → context.SafeReplacementAt candidate expected := by
  obtain ⟨_, encoded⟩ := Global.characteristic_defined hole expectedPeers
  exact synchronous_preciseness defaultValue encoded candidateGuarded candidateDistinct expectedGuarded expectedDistinct

end Mpst.Process.Sync
