import Mpst.Scoped.Async.Projection.Half

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName
local notation "S" => State (Fin n) Label SortName
local notation "Alts" => Alternatives (Fin n) Label SortName
local notation "GAlts" => Branches (Channel (Fin n)) Label SortName

private theorem ready_projects_empty {depth : Nat} {tracked : Cfsm.Channel n}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {first : S depth} {rest : Alts depth}
    (queue : ChannelProjection tracked (.branch (.ready channel) label sorts first rest) []) :
    ChannelProjection tracked first [] ∧ AlternativesProjection tracked rest [] := by
  cases queue with
  | ready _ head tail => exact ⟨head, tail⟩

mutual
  /-- A runtime global state with all projected queues empty is the embedding
of a synchronous global type. In particular, there is no pending choice under
a ready branch or a recursive binder. -/
  theorem initial_of_empty_queues :
      ∀ {depth : Nat} (state : S depth), QueueProjection state Cfsm.emptyQueues →
      ∃ global : G depth, initial global = state
    | _, .end, _ => ⟨.end, rfl⟩
    | _, .var index, _ => ⟨.var index, rfl⟩
    | _, .mu body, queues => by
      classical
      by_cases hasChannel : Nonempty (Cfsm.Channel n)
      · obtain ⟨tracked⟩ := hasChannel
        have queue := queues tracked
        generalize body = seen at queue ⊢
        cases queue with
        | mu original => exact ⟨.mu original, rfl⟩
      · obtain ⟨original, rfl⟩ := initial_of_empty_queues body (fun channel => (hasChannel ⟨channel⟩).elim)
        exact ⟨.mu original, rfl⟩
    | _, .branch (.ready channel) label sorts first rest, queues => by
      obtain ⟨first', rfl⟩ := initial_of_empty_queues first (fun tracked => (ready_projects_empty (queues tracked)).1)
      obtain ⟨rest', rfl⟩ :=
        initialAlternatives_of_empty rest (fun tracked => (ready_projects_empty (queues tracked)).2)
      exact ⟨.branch channel label sorts first' rest', rfl⟩
    | _, .branch (.pending channel selected) label sorts first rest, queues => by
      have queue := queues (fifoChannel channel)
      generalize empty : (Cfsm.emptyQueues (fifoChannel channel) : List (Label × List SortName)) = pending at queue
      cases queue with
      | pending picked _ => simp [Cfsm.emptyQueues, prependMessage] at empty

  private theorem initialAlternatives_of_empty :
      ∀ {depth : Nat} (rest : Alts depth),
      (∀ channel, AlternativesProjection channel rest []) →
      ∃ globals : GAlts depth, initialAlternatives globals = rest
    | _, .nil, _ => ⟨.nil, rfl⟩
    | _, .cons label sorts first rest, queues => by
      have split (channel : Cfsm.Channel n) :
          ChannelProjection channel first [] ∧ AlternativesProjection channel rest [] := by
        cases queues channel with
        | cons firstQueue restQueue => exact ⟨firstQueue, restQueue⟩
      obtain ⟨first', rfl⟩ := initial_of_empty_queues first (fun channel => (split channel).1)
      obtain ⟨rest', rfl⟩ := initialAlternatives_of_empty rest (fun channel => (split channel).2)
      exact ⟨.cons label sorts first' rest', rfl⟩
end

private abbrev IsInitial (state : S 0) : Prop := ∃ global : G 0, initial global = state

private theorem IsInitial.unfold {body : S 1} (encoded : IsInitial (.mu body)) :
    IsInitial body.unfold := by
  obtain ⟨global, same⟩ := encoded
  cases global <;> cases same
  exact ⟨_, initial_unfold _⟩

private theorem IsInitial.first {channel : Channel (Fin n)} {label : Label}
    {sorts : List SortName} {first : S 0} {rest : Alts 0}
    (encoded : IsInitial (.branch (.ready channel) label sorts first rest)) : IsInitial first := by
  obtain ⟨global, same⟩ := encoded
  cases global <;> cases same
  exact ⟨_, rfl⟩

private theorem IsInitial.no_pending {channel : Channel (Fin n)} {index : Nat}
    {label : Label} {sorts : List SortName} {first : S 0} {rest : Alts 0}
    (encoded : IsInitial (.branch (.pending channel index) label sorts first rest)) : False := by
  obtain ⟨global, same⟩ := encoded
  cases global <;> cases same

open Scoped.Local (Head)

def HasRendezvous (state : S 0) : Prop :=
  ∃ (action : Communication (Fin n) Label SortName) (middle after : S 0),
    Step ⟨.send, action⟩ state middle ∧ Step ⟨.receive, action⟩ middle after

private theorem ready_has_rendezvous (channel : Channel (Fin n)) (label : Label)
    (sorts : List SortName) (first : S 0) (rest : Alts 0) :
    HasRendezvous (.branch (.ready channel) label sorts first rest) :=
  ⟨⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩, _, first, .sendHead, .receiveHead⟩

private theorem CompatibleHead.has_rendezvous {StateType : Type}
    {role : Fin n} {rel : S 0 → StateType → Prop} {before : S 0}
    {head : Head (Fin n) Label SortName StateType}
    (covered : CompatibleHead role rel before head) (encoded : IsInitial before)
    (live : head ≠ .end) : HasRendezvous before := by
  induction covered with
  | absent => exact (live rfl).elim
  | unfold _ ih =>
    obtain ⟨action, middle, after, send, receive⟩ := ih encoded.unfold live
    exact ⟨action, middle, after, .unfold send, receive⟩
  | visible visible _ =>
    cases visible with
    | readySend => exact ready_has_rendezvous _ _ _ _ _
    | readyReceive => exact ready_has_rendezvous _ _ _ _ _
    | pendingReceive => exact encoded.no_pending.elim
  | readyHidden => exact ready_has_rendezvous _ _ _ _ _
  | pendingHidden => exact encoded.no_pending.elim

/-- If a projected local type is active, a global state with empty queues can
perform a send and its matching receive consecutively. -/
theorem exists_rendezvous_of_active {global : G 0} {config : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration (initial global) config) {role : Fin n}
    (active : ¬ Local.Exposes (config.endpoints role) .end) : HasRendezvous (initial global) := by
  obtain ⟨head, observed, _, compatible⟩ := (aligned.1 role).heads
  apply compatible.has_rendezvous ⟨global, rfl⟩
  intro done
  subst head
  obtain ⟨exposed, visible, view⟩ := observed
  cases exposed <;> simp [Local.headView] at view
  exact active visible

private theorem cover_ready_receive {StateType : Type}
    {related : S 0 → StateType → Prop} {channel : Channel (Fin n)}
    {first : S 0} {rest : Alts 0} {firstLabel label : Label} {firstSorts sorts : List SortName}
    {localHead : Head (Fin n) Label SortName StateType} {next : S 0}
    (covered : CompatibleHead channel.receiver related
      (.branch (.ready channel) firstLabel firstSorts first rest) localHead)
    (sent : Head.Step .send channel.receiver label sorts
      (.choice .send channel.receiver ⟨firstLabel, firstSorts, first⟩ rest.alternatives) next) :
    ∃ after, Head.Step .receive channel.sender label sorts localHead after := by
  cases covered with
  | absent absent => exact (absent (.ready (.inr rfl))).elim
  | visible visible merge =>
    cases visible with
    | readySend sender => exact (channel.distinct sender.symm).elim
    | readyReceive =>
      cases sent with
      | choose selected =>
        obtain ⟨_, received, _⟩ := merge.cover_step (.choose selected)
        exact ⟨_, received⟩
  | readyHidden _ other => exact (other rfl).elim

private theorem hidden_sender_forces_hidden_receiver {StateType : Type}
    {sender receiver : Fin n} {related : S 0 → StateType → Prop}
    {channel : Channel (Fin n)} {first : S 0} {rest : Alts 0}
    {firstLabel label : Label} {firstSorts sorts : List SortName}
    {head : Head (Fin n) Label SortName StateType} {next : StateType}
    (covered : CompatibleHead receiver related (.branch (.ready channel) firstLabel firstSorts first rest) head)
    (ready : Head.Step .receive sender label sorts head next)
    (senderOutside : sender ≠ channel.sender) :
    CompatibleHead receiver related first head := by
  cases covered with
  | absent => cases ready
  | visible visible merge =>
    obtain ⟨direction, peer⟩ := merge.step_action ready
    cases visible with
    | readySend => cases direction
    | readyReceive => exact (senderOutside peer).elim
  | readyHidden _ _ children => exact children .here

/-- At a state with no pending messages, matching sender and receiver heads
agree on every outgoing label. Hidden choices cannot expose a different
receiver action for an already poised rendezvous. -/
private theorem CompatibleHead.receive_of_send {SendState RecvState : Type}
    {sender receiver : Fin n} {before : S 0}
    {sending : S 0 → SendState → Prop} {receiving : S 0 → RecvState → Prop}
    {sendHead : Head (Fin n) Label SortName SendState}
    {recvHead : Head (Fin n) Label SortName RecvState}
    {label listenLabel : Label} {sorts listenSorts : List SortName}
    {sent : SendState} {listening : RecvState}
    (sendCovered : CompatibleHead sender sending before sendHead)
    (recvCovered : CompatibleHead receiver receiving before recvHead)
    (encoded : IsInitial before)
    (send : Head.Step .send receiver label sorts sendHead sent)
    (listen : Head.Step .receive sender listenLabel listenSorts recvHead listening) :
    ∃ next, Head.Step .receive sender label sorts recvHead next := by
  induction sendCovered with
  | absent => cases send
  | unfold _ ih =>
    cases recvCovered with
    | absent => cases listen
    | unfold inner => exact ih inner encoded.unfold send
  | visible visible merge =>
    have selected := merge.reflect_send send
    obtain ⟨direction, other⟩ := merge.step_action send
    cases visible with
    | readySend senderHere =>
      subst sender
      subst receiver
      obtain ⟨_, globalSend, _⟩ := selected
      exact cover_ready_receive recvCovered globalSend
    | readyReceive => cases direction
    | pendingReceive => cases direction
  | readyHidden outside _ _ ih =>
    exact ih .here (hidden_sender_forces_hidden_receiver recvCovered listen outside) encoded.first send
  | pendingHidden => exact encoded.no_pending.elim

theorem projected_receiver_covers_send {global : G 0} {config : Configuration n Label SortName}
    (aligned : HalfProjectsConfiguration (initial global) config)
    (channel : Cfsm.Channel n) {label listenLabel : Label} {sorts listenSorts : List SortName}
    {next listening : Endpoint n Label SortName}
    (send : Local.Step .send channel.receiver label sorts (config.endpoints channel.sender) next)
    (listen : Local.Step .receive channel.sender listenLabel listenSorts (config.endpoints channel.receiver) listening) :
    ∃ after, Local.Step .receive channel.sender label sorts (config.endpoints channel.receiver) after := by
  obtain ⟨_, sendView, _, sendCovered⟩ := (aligned.1 channel.sender).heads
  obtain ⟨_, recvView, _, recvCovered⟩ := (aligned.1 channel.receiver).heads
  obtain ⟨_, sendObserved, sent⟩ := Local.observes_step_iff.mpr send
  obtain ⟨_, listenerObserved, listener⟩ := Local.observes_step_iff.mpr listen
  obtain rfl := Local.observes_functional sendObserved sendView
  obtain rfl := Local.observes_functional listenerObserved recvView
  obtain ⟨_, receive⟩ := sendCovered.receive_of_send recvCovered ⟨global, rfl⟩ sent listener
  exact ⟨_, Local.observes_step_iff.mp ⟨_, recvView, receive⟩⟩

end Mpst.Scoped.Async
