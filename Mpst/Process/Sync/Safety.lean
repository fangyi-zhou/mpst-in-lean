import Mpst.Process.Sync.Semantics
import Mpst.Scoped.Subtyping.SyncRefutation

namespace Mpst.Process.Sync

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

private theorem rendezvous_of_moves {State Payload : Type}
    {move : Direction → Fin n → Payload → State → State → Prop}
    {channel : Cfsm.Channel n} {message : Payload} {before : Fin n → State}
    {senderNext receiverNext : State}
    (send : move .send channel.receiver message (before channel.sender) senderNext)
    (receive : move .receive channel.sender message (before channel.receiver) receiverNext) :
    ∃ after, Rendezvous move channel message before after ∧
      after channel.sender = senderNext ∧ after channel.receiver = receiverNext := by
  let after : Fin n → State := fun role =>
    if role = channel.sender then senderNext
    else if role = channel.receiver then receiverNext
    else before role
  have sender : after channel.sender = senderNext := by simp [after]
  have receiver : after channel.receiver = receiverNext := by simp [after, channel.distinct.symm]
  refine ⟨after, ⟨sender.symm ▸ send, receiver.symm ▸ receive, ?_⟩, sender, receiver⟩
  intro role differentSender differentReceiver
  simp [after, differentSender, differentReceiver]

def TypeSuccessful (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  ∀ role, Scoped.Local.Exposes (types role) .end

/-- When two participants are ready to rendezvous on a channel, the receiver
accepts every label and payload signature offered by the sender. -/
def OutputCompatible (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  ∀ (channel : Cfsm.Channel n) label sorts next,
    Scoped.Local.Step .send channel.receiver label sorts (types channel.sender) next →
    (Scoped.Local.Ready (types channel.receiver) .receive channel.sender) →
    ∃ after, Scoped.Local.Step .receive channel.sender label sorts (types channel.receiver) after

/-- A state obligation lifted to all finite rendezvous paths, including the empty path. -/
def Always (P : Scoped.Async.Endpoints n Label SortName → Prop)
    (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  ∀ trace after, Run typeStep trace types after → P after

variable {φ P : Scoped.Async.Endpoints n Label SortName → Prop}
    {types after : Scoped.Async.Endpoints n Label SortName}

/-- An invariant witnesses a state obligation and survives every rendezvous. -/
structure Invariant (P φ : Scoped.Async.Endpoints n Label SortName → Prop) : Prop where
  holds : ∀ {types}, φ types → P types
  closed : ∀ {types after action}, φ types → typeStep action types after → φ after

theorem always_invariant (P : Scoped.Async.Endpoints n Label SortName → Prop) :
    Invariant P (Always P) where
  holds h := h [] _ .empty
  closed h move := fun _ _ run => h _ _ (.cons move run)

theorem Invariant.after_run (inv : Invariant P φ) (h : φ types)
    {trace} (run : Run typeStep trace types after) : φ after := by
  induction run with
  | empty => exact h
  | cons move _ ih => exact ih (inv.closed h move)

theorem Invariant.always (inv : Invariant P φ) (h : φ types) : Always P types :=
  fun _ _ run => inv.holds (inv.after_run h run)

/-- The synchronous analogue of Scalas and Yoshida (2019), Def. 4.1.
Local steps expose recursive heads internally. There is no separate unfolding transition. -/
abbrev SafetyProperty (φ : Scoped.Async.Endpoints n Label SortName → Prop) :=
  Invariant OutputCompatible φ

def CommunicationSafe (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  Always OutputCompatible types

theorem communicationSafe_iff :
    CommunicationSafe types ↔ ∃ φ, SafetyProperty φ ∧ φ types :=
  ⟨fun safe => ⟨CommunicationSafe, always_invariant _, safe⟩,
   fun ⟨_, inv, h⟩ => inv.always h⟩

def TypeProgress (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  TypeSuccessful types ∨ ∃ action next, typeStep action types next

def DeadlockFree (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  Always TypeProgress types

/-- The original synchronous safety condition additionally requires progress. -/
def TypeSafe (types : Scoped.Async.Endpoints n Label SortName) : Prop :=
  Always (fun state => OutputCompatible state ∧ TypeProgress state) types

theorem typeSafe_iff : TypeSafe types ↔ CommunicationSafe types ∧ DeadlockFree types :=
  ⟨fun safe => ⟨fun _ _ run => (safe _ _ run).1, fun _ _ run => (safe _ _ run).2⟩,
   fun ⟨safe, free⟩ _ _ run => ⟨safe _ _ run, free _ _ run⟩⟩

theorem typeSafe_property : SafetyProperty (TypeSafe (n := n) (Label := Label) (SortName := SortName)) where
  holds safe := (safe [] _ .empty).1
  closed safe move := fun _ _ run => safe _ _ (.cons move run)

theorem TypeSafe.initial {types : Scoped.Async.Endpoints n Label SortName} (safe : TypeSafe types) :
    OutputCompatible types ∧ (TypeSuccessful types ∨ ∃ action next, typeStep action types next) :=
  safe [] types .empty

theorem TypeSafe.after_step {types after : Scoped.Async.Endpoints n Label SortName}
    {action : TypeAction n Label SortName} (safe : TypeSafe types) (move : typeStep action types after) :
    TypeSafe after :=
  typeSafe_property.closed safe move

theorem typed_progress {programs : Programs n Label Value} {types : Scoped.Async.Endpoints n Label SortName}
    (typed : AllTyped programs types) (compatible : OutputCompatible types)
    (ready : TypeSuccessful types ∨ ∃ action after, typeStep action types after) :
    Successful programs ∨ ∃ action after, step action programs after := by
  rcases ready with done | ⟨⟨channel, label, sorts⟩, after, move⟩
  · exact .inl (fun role => (typed role).terminates (done role))
  · obtain ⟨message, _, send⟩ := (typed channel.sender).send_ready move.send
    obtain ⟨_, sendType, _⟩ := send.preservation (typed channel.sender)
    obtain ⟨_, receiveType⟩ := compatible channel message.label message.sorts _ sendType
      ⟨label, sorts, after channel.receiver, move.receive⟩
    obtain ⟨_, receive, _⟩ := (typed channel.receiver).receive_ready receiveType
    obtain ⟨residual, moved, _, _⟩ := rendezvous_of_moves (channel := channel) (before := programs)
      (move := fun direction peer message => Process.Step peer message direction) send receive
    exact .inr ⟨(channel, message), residual, moved⟩

/-- A session assembled from individually typed participants and a collective predicate. -/
structure TypedWith (φ : Scoped.Async.Endpoints n Label SortName → Prop)
    (programs : Programs n Label Value) (types : Scoped.Async.Endpoints n Label SortName) : Prop where
  typed : AllTyped programs types
  satisfies : φ types

variable {programs residual : Programs n Label Value}

theorem TypedWith.subject_reduction (typed : TypedWith φ programs types) (inv : Invariant P φ)
    {action} (move : step action programs residual) :
    ∃ next, typeStep action.erase types next ∧ TypedWith φ residual next := by
  obtain ⟨next, moved, preserved⟩ := step_preservation move typed.typed
  exact ⟨next, moved, preserved, inv.closed typed.satisfies moved⟩

theorem TypedWith.after_run (typed : TypedWith φ programs types) (inv : Invariant P φ)
    {trace} (run : Run step trace programs residual) :
    ∃ next, Run typeStep (trace.map Action.erase) types next ∧ TypedWith φ residual next := by
  obtain ⟨next, path, preserved⟩ := run_preservation run typed.typed
  exact ⟨next, path, preserved, inv.after_run typed.satisfies path⟩

/-- If the receiver can listen to this sender at all, it can accept the
specific concrete message chosen by the sender. -/
def RendezvousCompatible (programs : Programs n Label Value) : Prop :=
  ∀ (channel : Cfsm.Channel n) {message offered senderNext receiverNext},
    Process.Step channel.receiver message .send (programs channel.sender) senderNext →
    Process.Step channel.sender offered .receive (programs channel.receiver) receiverNext →
    ∃ next, Process.Step channel.sender message .receive (programs channel.receiver) next

theorem TypedWith.no_mismatch (typed : TypedWith φ programs types) (inv : SafetyProperty φ)
    {trace} (run : Run step trace programs residual) : RendezvousCompatible residual := by
  obtain ⟨_, _, preserved⟩ := typed.after_run inv run
  intro channel message _ _ _ send receive
  obtain ⟨_, sent, _⟩ := send.preservation (preserved.typed channel.sender)
  obtain ⟨_, heard, _⟩ := receive.preservation (preserved.typed channel.receiver)
  obtain ⟨_, accepted⟩ := inv.holds preserved.satisfies channel _ _ _ sent ⟨_, _, _, heard⟩
  obtain ⟨next, received, _⟩ :=
    (preserved.typed channel.receiver).receive_ready (message := message) accepted
  exact ⟨next, received⟩

theorem TypedWith.no_stuck (typed : TypedWith φ programs types) (inv : SafetyProperty φ)
    (progress : ∀ state, φ state → TypeProgress state) : ¬ CanGetStuck programs := by
  rintro ⟨_, _, run, live, stuck⟩
  obtain ⟨_, _, preserved⟩ := typed.after_run inv run
  rcases typed_progress preserved.typed (inv.holds preserved.satisfies)
      (progress _ preserved.satisfies) with done | ⟨action, next, move⟩
  · exact live done
  · exact stuck action next move

theorem typed_no_stuck {programs : Programs n Label Value} {types : Scoped.Async.Endpoints n Label SortName}
    (typed : AllTyped programs types) (safe : TypeSafe types) : ¬ CanGetStuck programs :=
  (TypedWith.mk typed safe).no_stuck typeSafe_property (fun _ h => h.initial.2)

/-- A process context provides all participants except one. -/
structure Context (n : Nat) (Label : Type) {SortName : Type} (Value : SortName → Type) where
  hole : Fin n
  peers : (role : Fin n) → role ≠ hole → Proc (Fin n) Label Value 0

def Context.plug (context : Context n Label Value) (program : Proc (Fin n) Label Value 0) :
    Programs n Label Value :=
  fun role => if others : role ≠ context.hole then context.peers role others else program

/-- A context accepts a local type if its peers admit a typing that is safe
when the hole has that type. -/
def Context.Accepts (context : Context n Label Value) (type : Scoped.Async.Endpoint n Label SortName) : Prop :=
  ∃ types : Scoped.Async.Endpoints n Label SortName, types context.hole = type ∧ TypeSafe types ∧
    ∀ role (other : role ≠ context.hole), Typed (context.peers role other) (types role)

/-- Operational replacement quantifies over safe multiparty contexts and every
implementation of the candidate type. -/
def Context.SafeReplacementAt (context : Context n Label Value)
    (candidate expected : Scoped.Async.Endpoint n Label SortName) : Prop :=
  context.Accepts expected →
    ∀ program, Typed (Value := Value) program candidate → ¬ CanGetStuck (context.plug program)

local notation "L" => Scoped.Async.Endpoint n Label SortName

/-- The unchanged case covers peers outside the hole. A changed local type
must have unique labels so a received message determines its continuation. -/
def Refines (actual expected : L) : Prop :=
  actual = expected ∨ (Scoped.Local.SyncSubtype actual expected ∧ Scoped.Local.Unambiguous actual)

theorem Refines.send {actual expected next : L} {peer : Fin n} {label : Label}
    {sorts : List SortName} (related : Refines actual expected)
    (move : Scoped.Local.Step .send peer label sorts actual next) :
    ∃ after, Scoped.Local.Step .send peer label sorts expected after ∧ Refines next after := by
  rcases related with rfl | ⟨subtype, unique⟩
  · exact ⟨next, move, .inl rfl⟩
  · obtain ⟨after, sent, residual⟩ := subtype.send move
    exact ⟨after, sent, .inr ⟨residual, unique.step move⟩⟩

theorem Refines.receive {actual expected next : L} {peer : Fin n} {label : Label}
    {sorts : List SortName} (related : Refines actual expected)
    (move : Scoped.Local.Step .receive peer label sorts expected next) :
    ∃ after, Scoped.Local.Step .receive peer label sorts actual after ∧ Refines after next := by
  rcases related with rfl | ⟨subtype, unique⟩
  · exact ⟨next, move, .inl rfl⟩
  · obtain ⟨after, received, residual⟩ := subtype.receive move
    exact ⟨after, received, .inr ⟨residual, unique.step received⟩⟩

theorem Refines.ready {actual expected : L} {dir : Direction} {peer : Fin n}
    (related : Refines actual expected) :
    Scoped.Local.Ready actual dir peer ↔ Scoped.Local.Ready expected dir peer := by
  rcases related with rfl | ⟨subtype, _⟩
  · exact Iff.rfl
  · exact subtype.ready_iff

/-- If the expected type accepts a matching receive, its continuation
relates to the actual next state used by the receive. -/
theorem Refines.match_receive {actual expected next : L} {peer : Fin n} {label : Label}
    {sorts : List SortName} (related : Refines actual expected)
    (actualMove : Scoped.Local.Step .receive peer label sorts actual next)
    (expectedMove : ∃ after, Scoped.Local.Step .receive peer label sorts expected after) :
    ∃ after, Scoped.Local.Step .receive peer label sorts expected after ∧ Refines next after := by
  rcases related with same | ⟨subtype, unique⟩
  · exact ⟨_, same ▸ actualMove, .inl rfl⟩
  · obtain ⟨after, receives⟩ := expectedMove
    obtain ⟨_, corresponding, residual⟩ := subtype.receive receives
    obtain same := unique.step_unique corresponding actualMove
    exact ⟨after, receives, .inr ⟨same ▸ residual, unique.step actualMove⟩⟩

private theorem Refines.terminates {actual expected : L} (related : Refines actual expected)
    (done : Scoped.Local.Exposes expected .end) : Scoped.Local.Exposes actual .end := by
  rcases related with rfl | ⟨subtype, _⟩
  · exact done
  · exact subtype.exposes_end done

local notation "Ts" => Scoped.Async.Endpoints n Label SortName

/-- Every type-level rendezvous of the replacement is simulated by the
expected configuration, with the original peers following the same steps. -/
private theorem simulate_replacement {actual expected next : Ts}
    {action : TypeAction n Label SortName} (move : typeStep action actual next)
    (related : ∀ role, Refines (actual role) (expected role))
    (compatible : OutputCompatible expected) :
    ∃ after, typeStep action expected after ∧ ∀ role, Refines (next role) (after role) := by
  rcases action with ⟨channel, label, sorts⟩
  obtain ⟨_, send, sent⟩ := (related channel.sender).send move.send
  have receiverReady := (related channel.receiver).ready.mp ⟨label, sorts, _, move.receive⟩
  obtain ⟨receiveNext, receive⟩ := compatible channel label sorts _ send receiverReady
  obtain ⟨_, recv, received⟩ := (related channel.receiver).match_receive move.receive ⟨receiveNext, receive⟩
  obtain ⟨after, moved, sender, receiver⟩ := rendezvous_of_moves
    (channel := channel) (before := expected) (message := (label, sorts))
    (move := fun dir peer payload => Scoped.Local.Step dir peer payload.1 payload.2) send recv
  refine ⟨after, moved, ?_⟩
  intro role
  by_cases active : role = channel.sender
  · subst role
    exact sender.symm ▸ sent
  by_cases activeReceiver : role = channel.receiver
  · subst role
    exact receiver.symm ▸ received
  rw [move.idle role active activeReceiver, moved.idle role active activeReceiver]
  exact related role

private theorem replacement_compatible {actual expected : Ts}
    (related : ∀ role, Refines (actual role) (expected role))
    (compatible : OutputCompatible expected) : OutputCompatible actual := by
  intro channel label sorts _ move ready
  obtain ⟨_, sent, _⟩ := (related channel.sender).send move
  obtain ⟨_, recv⟩ := compatible channel label sorts _ sent ((related channel.receiver).ready.mp ready)
  obtain ⟨after, received, _⟩ := (related channel.receiver).receive recv
  exact ⟨after, received⟩

private theorem replacement_progress {actual expected : Ts}
    (related : ∀ role, Refines (actual role) (expected role))
    (compatible : OutputCompatible expected)
    (ready : TypeSuccessful expected ∨ ∃ action after, typeStep action expected after) :
    TypeSuccessful actual ∨ ∃ action after, typeStep action actual after := by
  rcases ready with done | ⟨⟨channel, label, sorts⟩, after, move⟩
  · exact .inl fun role => (related role).terminates (done role)
  · obtain ⟨actualLabel, actualSorts, _, send⟩ :=
      (related channel.sender).ready.mpr ⟨label, sorts, after channel.sender, move.send⟩
    have receiverReady :=
      (related channel.receiver).ready.mpr ⟨label, sorts, after channel.receiver, move.receive⟩
    obtain ⟨_, recv⟩ := replacement_compatible related compatible channel actualLabel actualSorts _ send receiverReady
    obtain ⟨after, moved, _, _⟩ := rendezvous_of_moves
      (channel := channel) (before := actual) (message := (actualLabel, actualSorts))
      (move := fun dir peer payload => Scoped.Local.Step dir peer payload.1 payload.2) send recv
    exact .inr ⟨(channel, actualLabel, actualSorts), after, moved⟩

private theorem replacement_safe {actual expected : Ts}
    (related : ∀ role, Refines (actual role) (expected role)) (safe : TypeSafe expected) :
    TypeSafe actual := by
  intro trace after run
  induction run generalizing expected with
  | empty =>
    obtain ⟨compatible, ready⟩ := safe.initial
    exact ⟨replacement_compatible related compatible, replacement_progress related compatible ready⟩
  | cons move _ ih =>
    obtain ⟨_, matched, residual⟩ := simulate_replacement move related safe.initial.1
    exact ih residual (safe.after_step matched)

private theorem Context.safeReplacementAt_of_refines (context : Context n Label Value)
    {candidate expected : L} (subtype : Refines candidate expected) :
    context.SafeReplacementAt candidate expected := by
  rintro ⟨types, atHole, safe, peersTyped⟩ program typed
  let replaced : Ts := fun role => if role = context.hole then candidate else types role
  have related (role : Fin n) : Refines (replaced role) (types role) := by
    by_cases hole : role = context.hole
    · subst role
      simpa [replaced, atHole] using subtype
    · exact .inl (by simp [replaced, hole])
  apply typed_no_stuck (types := replaced) ?_ (replacement_safe related safe)
  intro role
  by_cases shared : role = context.hole
  · subst role
    simpa [Context.plug, replaced] using typed
  · simpa [Context.plug, replaced, shared] using peersTyped role shared

theorem Context.safeReplacementAt_refl (context : Context n Label Value) (type : L) :
    context.SafeReplacementAt type type :=
  context.safeReplacementAt_of_refines (.inl rfl)

/-- Synchronous subtyping is sound for replacement in safe multiparty
contexts. The candidate's reachable menus have distinct labels. -/
theorem Context.safeReplacementAt_of_subtype (context : Context n Label Value) {candidate expected : L}
    (subtype : Scoped.Local.SyncSubtype candidate expected)
    (wellFormed : Scoped.Local.Unambiguous candidate) :
    context.SafeReplacementAt candidate expected :=
  context.safeReplacementAt_of_refines (.inr ⟨subtype, wellFormed⟩)

theorem Context.safeReplacementAt_of_validated_subtype [DecidableEq Label]
    (context : Context n Label Value) {candidate expected : L}
    (subtype : Scoped.Local.SyncSubtype candidate expected)
    (guarded : candidate.guarded) (distinct : candidate.distinctLabels) :
    context.SafeReplacementAt candidate expected :=
  context.safeReplacementAt_of_subtype subtype (Scoped.Local.Unambiguous.of_validated guarded distinct)

end Mpst.Process.Sync
