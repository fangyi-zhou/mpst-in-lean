import Mpst.Scoped.Async.Local
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type} {depth target : Nat}

section
variable {ρ : Type}

mutual
  theorem initial_rename : ∀ {depth target : Nat} (term : Scoped.Global ρ Label SortName depth)
      (rho : Fin depth → Fin target), initial (term.rename rho) = (initial term).rename rho
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, rho => by simp only [Term.rename, initial, initial_rename body]
    | _, _, .branch _ _ _ next rest, _ => by
      simp only [Term.rename, initial, initial_rename next, initialAlternatives_rename rest]

  theorem initialAlternatives_rename : ∀ {depth target : Nat}
      (rest : Branches (Scoped.Channel ρ) Label SortName depth) (rho : Fin depth → Fin target),
      initialAlternatives (rest.rename rho) = (initialAlternatives rest).rename rho
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [Branches.rename, initialAlternatives, initial_rename next, initialAlternatives_rename rest]
end

private theorem initial_liftSubstitution (sigma : Fin depth → Scoped.Global ρ Label SortName target) :
    (fun index => initial (liftSubstitution sigma index)) =
      liftSubstitution (fun index => initial (sigma index)) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index
  · rfl
  · simp [initial_rename]

mutual
  theorem initial_substitute : ∀ {depth target : Nat} (term : Scoped.Global ρ Label SortName depth)
      (sigma : Fin depth → Scoped.Global ρ Label SortName target),
      initial (term.substitute sigma) = (initial term).substitute (fun i => initial (sigma i))
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, _ => by
      simp only [Term.substitute, initial, initial_substitute body, initial_liftSubstitution]
    | _, _, .branch _ _ _ next rest, _ => by
      simp only [Term.substitute, initial, initial_substitute next, initialAlternatives_substitute rest]

  theorem initialAlternatives_substitute : ∀ {depth target : Nat}
      (rest : Branches (Scoped.Channel ρ) Label SortName depth)
      (sigma : Fin depth → Scoped.Global ρ Label SortName target),
      initialAlternatives (rest.substitute sigma) =
        (initialAlternatives rest).substitute (fun i => initial (sigma i))
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ next rest, _ => by
      simp only [Branches.substitute, initialAlternatives, initial_substitute next,
        initialAlternatives_substitute rest]
end

theorem initial_unfold (body : Scoped.Global ρ Label SortName (depth + 1)) :
    initial body.unfold = (initial body).unfold := by
  unfold Term.unfold
  rw [initial_substitute]
  congr 1
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> rfl

theorem initial_exposes {source head : Scoped.Global ρ Label SortName 0}
    (visible : Term.Exposes source head) : Term.Exposes (initial source) (initial head) := by
  induction visible with
  | «end» => exact .end
  | branch => exact .branch
  | unfold _ ih => exact .unfold (initial_unfold _ ▸ ih)

end

def fifoChannel (channel : Scoped.Channel (Fin n)) : Cfsm.Channel n :=
  ⟨channel.sender, channel.receiver, channel.distinct⟩

theorem fifoChannel_eq_iff {left right : Scoped.Channel (Fin n)} :
    fifoChannel left = fifoChannel right ↔ left = right := by
  cases left
  cases right
  simp [fifoChannel]

private theorem fifoChannel_communication (a : Communication (Fin n) Label SortName) (d : Direction) :
    fifoChannel (Global.channel a) = (Event.toCfsm ⟨d, a⟩).channel := rfl

private abbrev Messages (Label SortName : Type) := List (Label × List SortName)

def prependMessage (tracked channel : Cfsm.Channel n) (message : Label × List SortName)
    (messages : Messages Label SortName) : Messages Label SortName :=
  if tracked = channel then message :: messages else messages

local notation "G" => State (Fin n) Label SortName depth
local notation "Alts" => Alternatives (Fin n) Label SortName depth

mutual
  /-- The pending messages for one channel. Ready choices agree across their
  alternatives and have an empty queue on their own channel. Pending choices
  contribute the selected message ahead of pending messages in their continuation. -/
  inductive ChannelProjection (tracked : Cfsm.Channel n) : G → Messages Label SortName → Prop where
    | end : ChannelProjection tracked .end []
    | var : ChannelProjection tracked (.var index) []
    | mu (body : Scoped.Global (Fin n) Label SortName (depth + 1)) :
        ChannelProjection tracked (.mu (initial body)) []
    | ready :
        (tracked = fifoChannel channel → messages = []) →
        ChannelProjection tracked first messages → AlternativesProjection tracked rest messages →
        ChannelProjection tracked (.branch (.ready channel) label sorts first rest) messages
    | pending :
        At selectedLabel selectedSorts next selected (.cons label sorts first rest) →
        ChannelProjection tracked next messages →
        ChannelProjection tracked (.branch (.pending channel selected) label sorts first rest)
          (prependMessage tracked (fifoChannel channel) (selectedLabel, selectedSorts) messages)

  inductive AlternativesProjection (tracked : Cfsm.Channel n) : Alts → Messages Label SortName → Prop where
    | nil : AlternativesProjection tracked .nil messages
    | cons : ChannelProjection tracked next messages → AlternativesProjection tracked rest messages →
        AlternativesProjection tracked (.cons label sorts next rest) messages
end

mutual
  theorem initial_projects_channel (tracked : Cfsm.Channel n) : ∀ {depth : Nat}
      (global : Scoped.Global (Fin n) Label SortName depth), ChannelProjection tracked (initial global) []
    | _, .end => .end
    | _, .var _ => .var
    | _, .mu body => .mu body
    | _, .branch _ _ _ first rest =>
      .ready (fun _ => rfl) (initial_projects_channel tracked first)
        (initialAlternatives_project_channel tracked rest)

  theorem initialAlternatives_project_channel (tracked : Cfsm.Channel n) : ∀ {depth : Nat}
      (rest : Branches (Scoped.Channel (Fin n)) Label SortName depth),
      AlternativesProjection tracked (initialAlternatives rest) []
    | _, .nil => .nil
    | _, .cons _ _ next rest =>
      .cons (initial_projects_channel tracked next) (initialAlternatives_project_channel tracked rest)
end

/-- Exposing leading recursion preserves the projected FIFO. -/
theorem ChannelProjection.expose {global head : G} {tracked : Cfsm.Channel n} {messages : Messages Label SortName}
    (fifo : ChannelProjection tracked global messages) (exposed : Term.Exposes global head) :
    ChannelProjection tracked head messages := by
  induction exposed generalizing messages with
  | «end» | branch => exact fifo
  | unfold _ ih =>
    cases fifo with
    | mu source => exact ih (initial_unfold source ▸ initial_projects_channel tracked source.unfold)

def QueueProjection (state : G) (queues : Cfsm.Queues n (Label × List SortName)) : Prop :=
  ∀ channel, ChannelProjection channel state (queues channel)

theorem initial_projects_queues (global : Scoped.Global (Fin n) Label SortName depth) :
    QueueProjection (initial global) Cfsm.emptyQueues :=
  fun channel => initial_projects_channel channel global

theorem At.unique {ρ : Type} {label other : Label} {sorts payload : List SortName}
    {next continuation : State ρ Label SortName depth}
    {index : Nat} {rest : Alternatives ρ Label SortName depth} (atOne : At label sorts next index rest)
    (atTwo : At other payload continuation index rest) :
    label = other ∧ sorts = payload ∧ next = continuation := by
  induction atOne with
  | here => cases atTwo; exact ⟨rfl, rfl, rfl⟩
  | there _ ih => cases atTwo; exact ih ‹_›

theorem AlternativesProjection.at {tracked : Cfsm.Channel n} {rest : Alts}
    {label : Label} {sorts : List SortName} {next : G} {index : Nat}
    {messages : Messages Label SortName} (pos : At label sorts next index rest)
    (projected : AlternativesProjection tracked rest messages) :
    ChannelProjection tracked next messages := by
  induction pos with
  | here => cases projected; assumption
  | there _ ih => cases projected; exact ih ‹_›

namespace QueueProjection

/-- The update to one channel induced by a FIFO action. -/
def advance (event : FifoEvent n Label SortName) (tracked : Cfsm.Channel n)
    (messages : Messages Label SortName) : Messages Label SortName :=
  if tracked = event.channel then
    match event.direction with
    | .send => messages ++ [event.message]
    | .receive => messages.tail
  else messages

/-- A receive on the tracked channel must match the FIFO head. -/
def ReadyToReceive (event : FifoEvent n Label SortName) (tracked : Cfsm.Channel n)
    (messages : Messages Label SortName) : Prop :=
  tracked = event.channel → event.direction = .receive → messages = event.message :: messages.tail

theorem advance_prepend (event : FifoEvent n Label SortName) (tracked channel : Cfsm.Channel n)
    (message : Label × List SortName) (messages : Messages Label SortName)
    (permitted : event.direction = .send ∨ event.channel ≠ channel) :
    advance event tracked (prependMessage tracked channel message messages) =
      prependMessage tracked channel message (advance event tracked messages) := by
  by_cases active : tracked = event.channel
  · by_cases trackedPending : tracked = channel
    · rcases permitted with sending | different
      · simp only [advance, prependMessage, ite_eq_left active, ite_eq_left trackedPending, sending, List.cons_append]
      · exact (different (active.symm.trans trackedPending)).elim
    · simp [prependMessage, trackedPending]
  · simp [advance, active]

theorem readyToReceive_prepend (event : FifoEvent n Label SortName) (tracked channel : Cfsm.Channel n)
    (message : Label × List SortName) (messages : Messages Label SortName)
    (permitted : event.direction = .send ∨ event.channel ≠ channel)
    (ready : ReadyToReceive event tracked messages) :
    ReadyToReceive event tracked (prependMessage tracked channel message messages) := by
  intro active direction
  have trackedDifferent : tracked ≠ channel := by
    intro trackedPending
    rcases permitted with sending | different
    · cases direction.symm.trans sending
    · exact different (active.symm.trans trackedPending)
  simpa [prependMessage, trackedDifferent] using ready active direction

private theorem permission_of_other_receiver (event : Event (Fin n) Label SortName)
    (channel : Scoped.Channel (Fin n)) (different : event.subject ≠ channel.receiver) :
    event.toCfsm.direction = .send ∨ event.toCfsm.channel ≠ fifoChannel channel := by
  cases direction : event.direction with
  | send => exact .inl direction
  | receive =>
    right
    intro same
    apply different
    simpa [Event.subject, direction, Event.toCfsm, fifoChannel] using congrArg Cfsm.Channel.receiver same

theorem head_send {a : Communication (Fin n) Label SortName}
    {tracked : Cfsm.Channel n} {messages : Messages Label SortName}
    (empty : tracked = fifoChannel (Global.channel a) → messages = []) :
    prependMessage tracked (fifoChannel (Global.channel a)) (a.label, a.payloads) messages =
      advance (Event.toCfsm ⟨.send, a⟩) tracked messages := by
  by_cases active : tracked = fifoChannel (Global.channel a)
  · simp only [prependMessage, advance, ← fifoChannel_communication, active, ite_eq_left, empty active]
    rfl
  · simp [prependMessage, advance, ← fifoChannel_communication, active]

theorem head_receive {a : Communication (Fin n) Label SortName}
    {tracked : Cfsm.Channel n} {messages : Messages Label SortName} :
    let before := prependMessage tracked (fifoChannel (Global.channel a)) (a.label, a.payloads) messages
    advance (Event.toCfsm ⟨.receive, a⟩) tracked before = messages ∧
    ReadyToReceive (Event.toCfsm ⟨.receive, a⟩) tracked before := by
  dsimp
  constructor
  · by_cases active : tracked = fifoChannel (Global.channel a)
    · simp only [prependMessage, advance, ← fifoChannel_communication, active, ite_eq_left]
      rfl
    · simp [prependMessage, advance, ← fifoChannel_communication, active]
  · intro active _
    rw [← fifoChannel_communication] at active
    simp [prependMessage, active, Event.toCfsm]

private theorem step_projects_channel {event : Event (Fin n) Label SortName}
    {before after : G} (step : Step event before after) (tracked : Cfsm.Channel n)
    {messages : Messages Label SortName} (projected : ChannelProjection tracked before messages) :
    ChannelProjection tracked after (advance event.toCfsm tracked messages) ∧
    ReadyToReceive event.toCfsm tracked messages := by
  revert messages
  refine Step.rec
    (motive_1 := fun event before after _ => ∀ {messages},
      ChannelProjection tracked before messages →
      ChannelProjection tracked after (advance event.toCfsm tracked messages) ∧
      ReadyToReceive event.toCfsm tracked messages)
    (motive_2 := fun event before after _ => ∀ {messages},
      AlternativesProjection tracked before messages →
      AlternativesProjection tracked after (advance event.toCfsm tracked messages))
    (motive_3 := fun event index before after _ => ∀ {label sorts next messages},
      At label sorts next index before → ChannelProjection tracked next messages →
      ∃ nextAfter, At label sorts nextAfter index after ∧
        ChannelProjection tracked nextAfter (advance event.toCfsm tracked messages) ∧
        ReadyToReceive event.toCfsm tracked messages)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro next rest a messages projected
    cases projected with
    | ready empty first _ =>
      exact ⟨head_send empty ▸ .pending .here first, by intro _ no; cases no⟩
  · intro next index rest label sorts first a selected messages projected
    cases projected with
    | ready empty _ tail =>
      exact ⟨head_send empty ▸ .pending (.there selected) (tail.at selected), by intro _ no; cases no⟩
  · intro next rest a messages projected
    cases projected with
    | pending selected continuation =>
      cases selected
      exact ⟨head_receive.1.symm ▸ continuation, head_receive.2⟩
  · intro next index rest label sorts first a selected messages projected
    cases projected with
    | pending pos continuation =>
      cases pos with
      | there pos =>
        obtain ⟨rfl, rfl, rfl⟩ := At.unique selected pos
        exact ⟨head_receive.1.symm ▸ continuation, head_receive.2⟩
  · intro event body after step ih messages projected
    cases projected with
    | mu original =>
      exact ih (initial_unfold original ▸ initial_projects_channel tracked original.unfold)
  · intro first nextFirst rest nextRest label sorts event channel differentSender differentReceiver
      step steps ih ihAll messages projected
    cases projected with
    | ready empty firstProjected restProjected =>
      obtain ⟨firstAfter, receive⟩ := ih firstProjected
      refine ⟨.ready ?_ firstAfter (ihAll restProjected), receive⟩
      intro trackedChannel
      have inactive : tracked ≠ event.toCfsm.channel := by
        intro active
        have same := active.symm.trans trackedChannel
        cases h : event.direction with
        | send =>
          have sender := congrArg Cfsm.Channel.sender same
          exact differentSender (by simpa [Event.toCfsm, fifoChannel, Event.subject, h] using sender)
        | receive =>
          have receiver := congrArg Cfsm.Channel.receiver same
          exact differentReceiver (by simpa [Event.toCfsm, fifoChannel, Event.subject, h] using receiver)
      simpa [advance, inactive] using empty trackedChannel
  · intro first nextFirst label sorts rest event channel different step ih messages projected
    cases projected with
    | pending selected continuation =>
      cases selected
      obtain ⟨firstAfter, receive⟩ := ih continuation
      have permitted := permission_of_other_receiver event channel different
      exact ⟨(advance_prepend event.toCfsm tracked (fifoChannel channel) (label, sorts) _ permitted).symm ▸
        .pending .here firstAfter, readyToReceive_prepend event.toCfsm tracked (fifoChannel channel) (label, sorts) _ permitted receive⟩
  · intro index rest nextRest label sorts first event channel different step ih messages projected
    cases projected with
    | pending selected continuation =>
      cases selected with
      | there selected =>
        obtain ⟨_, pos, projected, receive⟩ := ih selected continuation
        have permitted := permission_of_other_receiver event channel different
        exact ⟨(advance_prepend event.toCfsm tracked (fifoChannel channel) _ _ permitted).symm ▸ .pending (.there pos) projected,
          readyToReceive_prepend event.toCfsm tracked (fifoChannel channel) _ _ permitted receive⟩
  · intro event messages _
    exact .nil
  · intro event before after rest nextRest label sorts step steps ih ihAll messages projected
    cases projected with
    | cons first rest => exact .cons (ih first).1 (ihAll rest)
  · intro event before after label sorts rest step ih _ _ _ _ selected projected
    cases selected
    exact ⟨after, .here, (ih projected).1, (ih projected).2⟩
  · intro event index rest nextRest label sorts next step ih _ _ _ _ selected projected
    cases selected with
    | there pos =>
      obtain ⟨after, afterPos, nextProjected, receive⟩ := ih pos projected
      exact ⟨after, .there afterPos, nextProjected, receive⟩

theorem step_of_channels {event : FifoEvent n Label SortName} {after : G}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (projectedStep : ∀ channel, ChannelProjection channel after (advance event channel (queues channel)) ∧
      ReadyToReceive event channel (queues channel)) :
    ∃ next, Cfsm.QueueStep event queues next ∧ QueueProjection after next := by
  let next := fun tracked => advance event tracked (queues tracked)
  refine ⟨next, ⟨?_, ?_⟩, fun channel => (projectedStep channel).1⟩
  · cases direction : event.direction with
    | send => simp [next, advance, direction]
    | receive =>
      simpa [next, advance, direction] using (projectedStep event.channel).2 rfl direction
  · intro channel different
    simp [next, advance, different]

theorem run_of_steps {step : Event (Fin n) Label SortName → G → G → Prop}
    (preserved : ∀ {event before after}, step event before after →
      ∀ {queues : Cfsm.Queues n (Label × List SortName)}, QueueProjection before queues →
        ∃ next, Cfsm.QueueStep event.toCfsm queues next ∧ QueueProjection after next)
    {trace : List (Event (Fin n) Label SortName)} {before after : G}
    (run : Run step trace before after) {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) :
    ∃ next, Run Cfsm.QueueStep (trace.map Event.toCfsm) queues next ∧ QueueProjection after next := by
  induction run generalizing queues with
  | empty => exact ⟨queues, .empty, projected⟩
  | cons step _ ih =>
    obtain ⟨middle, queued, middleProjection⟩ := preserved step projected
    obtain ⟨next, rest, residual⟩ := ih middleProjection
    exact ⟨next, .cons queued rest, residual⟩

end QueueProjection

/-- Global reduction changes the projected buffers by exactly the same FIFO
operation as the local and CFSM products. -/
theorem step_projects_queues {event : Event (Fin n) Label SortName} {before after : G}
    (step : Step event before after) {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) :
    ∃ next, Cfsm.QueueStep event.toCfsm queues next ∧ QueueProjection after next :=
  QueueProjection.step_of_channels (fun channel => QueueProjection.step_projects_channel step channel (projected channel))

/-- Every global run determines a run of the queues and projects to its
residual queues at the end. -/
theorem run_projects_queues {trace : List (Event (Fin n) Label SortName)} {before after : G}
    (run : Run Step trace before after) {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) :
    ∃ next, Run Cfsm.QueueStep (trace.map Event.toCfsm) queues next ∧ QueueProjection after next :=
  QueueProjection.run_of_steps step_projects_queues run projected

theorem ChannelProjection.unique {tracked : Cfsm.Channel n} {state : G}
    {first second : Messages Label SortName}
    (projected : ChannelProjection tracked state first) (other : ChannelProjection tracked state second) :
    first = second := by
  revert second
  refine ChannelProjection.rec
    (motive_1 := fun state first _ =>
      ∀ {second}, ChannelProjection tracked state second → first = second)
    (motive_2 := fun _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ projected
  · intro _ other
    cases other
    rfl
  · intro _ _ other
    cases other
    rfl
  · intro body second other
    generalize eq : Term.mu (initial body) = state at other
    cases other <;> first | rfl | cases eq
  · intro _ _ _ _ _ _ _ _ _ headAgreement _ _ other
    cases other with
    | ready _ nextHead _ => exact headAgreement nextHead
  · intro _ _ _ _ _ _ _ _ _ _ selected _ agreement _ other
    cases other with
    | pending nextSelected nextContinuation =>
      obtain ⟨rfl, rfl, rfl⟩ := At.unique selected nextSelected
      rw [agreement nextContinuation]
  · intros
    trivial
  · intros
    trivial

theorem QueueProjection.unique {state : G} {first second : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection state first) (other : QueueProjection state second) :
    first = second := by
  funext channel
  exact (projected channel).unique (other channel)

end Mpst.Scoped.Async
