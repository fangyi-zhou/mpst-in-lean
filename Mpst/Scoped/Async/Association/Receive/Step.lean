import Mpst.Scoped.Async.Association.Definition
import Mpst.Scoped.Async.Association.Context.Input

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Observe)
open Local.Async (InputContext Tree Prunes)

variable {n : Nat} {Label SortName Endpoint : Type} [DecidableEq Label]
variable {sendPayload : List SortName → List SortName → Prop}
variable {observe : Observe (Fin n) Label SortName Endpoint}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Alt" => Alternative Label SortName Endpoint

/-- The global receive that consumes the given FIFO message. -/
def receiveEvent (channel : Cfsm.Channel n) (label : Label) (sorts : List SortName) :
    Event (Fin n) Label SortName :=
  ⟨.receive, ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩⟩

private theorem same_channel {tracked : Cfsm.Channel n} {channel : Scoped.Channel (Fin n)}
    (sender : channel.sender = tracked.sender) (receiver : channel.receiver = tracked.receiver) :
    tracked = fifoChannel channel := by
  cases tracked
  cases channel
  simp_all [fifoChannel]

/-- A queued message can be received globally whenever the receiver projection
exposes a finite input context for its sender. The FIFO head fixes the label
and payload uniformly under every hidden branch. -/
theorem Projects.receive_of_fifo_head (functional : observe.Functional)
    {tracked : Cfsm.Channel n} {label : Label} {sorts : List SortName} {messages : List (Label × List SortName)}
    {before : R} {queue : Q} {endpoint : Endpoint} {accepted : Label → List SortName → Prop}
    (fifo : ChannelProjection tracked before ((label, sorts) :: messages))
    (projected : Projects observe tracked.receiver before queue endpoint)
    (input : InputContext observe tracked.sender accepted endpoint) :
    ∃ after, StepWith sendPayload (receiveEvent tracked label sorts) before after ∧ accepted label sorts := by
  let event := receiveEvent tracked label sorts
  let main (before : R) := ∀ {queue endpoint}, Projects observe tracked.receiver before queue endpoint →
    InputContext observe tracked.sender accepted endpoint →
    ∃ after, StepWith sendPayload event before after ∧ accepted label sorts
  have move : ∀ {before contents}, ChannelProjection tracked before contents →
      contents = (label, sorts) :: messages → main before := by
    intro before contents fifo
    induction fifo using ChannelProjection.rec
      (motive_2 := fun before contents _ =>
        contents = (label, sorts) :: messages →
        ∀ {queue : Q} {menu : List Alt},
          MenuMatches (fun next localType => Projects observe tracked.receiver next queue localType) menu before →
          (∀ alt ∈ menu, InputContext observe tracked.sender accepted alt.next) →
          ∃ after, StepMenuWith sendPayload event false before after)
    case «end» => intro impossible; cases impossible
    case var => intro impossible; cases impossible
    case mu => intro impossible; cases impossible
    case nil => exact ⟨.nil, .nil⟩
    case cons =>
      rename_i first contents rest tag payload hp hr one others full queue menu paired inputs
      cases paired with
      | cons next tail =>
        obtain ⟨after, moved, _⟩ := one full next (inputs _ List.mem_cons_self)
        obtain ⟨remaining, movedRest⟩ := others full tail (fun alt present => inputs alt (List.mem_cons_of_mem _ present))
        exact ⟨.cons tag payload after remaining, .keep moved movedRest⟩
    case ready =>
      rename_i channel contents first rest name payload empty hp hr one others
      intro full queue endpoint projected input
      obtain ⟨_, _, _, exposed, projection⟩ := projected.heads
      obtain rfl := exposed.unique Term.Exposes.branch
      have continues : ∀ {menu}, MenuMatches (fun next localType => Projects observe tracked.receiver next queue localType)
          menu (.cons name payload first rest) →
          (∀ alt ∈ menu, InputContext observe tracked.sender accepted alt.next) →
          tracked.receiver ≠ channel.sender →
          ∃ after, StepWith sendPayload event (.branch (.ready channel) name payload first rest) after ∧ accepted label sorts := by
        intro menu paired inputs different
        cases paired with
        | cons firstProjection otherProjections =>
          obtain ⟨after, moved, accepted⟩ := one full firstProjection (inputs _ List.mem_cons_self)
          obtain ⟨nextRest, movedRest⟩ :=
            others full otherProjections (fun alt present => inputs alt (List.mem_cons_of_mem _ present))
          exact ⟨.branch (.ready channel) name payload after nextRest, .underReady different (.keep moved movedRest), accepted⟩
      cases projection with
      | readyActive role visible order paired =>
        cases role with
        | readySend sender =>
          exact (input.excludes_send observe tracked.sender accepted functional visible).elim
        | readyReceive receiver =>
          have different : channel.sender ≠ tracked.sender := by
            intro same
            cases (empty (same_channel same receiver.symm)).symm.trans full
          exact continues paired (fun alt present =>
            input.descend observe tracked.sender accepted functional different visible (order.mem_iff.mpr present))
            (fun same => channel.distinct (same.symm.trans receiver))
      | readyHidden sender _ paired merged =>
        exact continues paired (fun alt member =>
          input.of_halfSupertype observe tracked.sender accepted functional
            (merged.lower (List.mem_map_of_mem member))) sender
    case pending =>
      rename_i actual actualPayload next selected name payload first rest contents channel chosen hp ih
      intro full queue endpoint projected input
      obtain ⟨_, _, _, exposed, projection⟩ := projected.heads
      obtain rfl := exposed.unique Term.Exposes.branch
      cases projection with
      | pendingSender sender _ child =>
        cases chosen
        have different : tracked ≠ fifoChannel channel := fun same =>
          channel.distinct ((congrArg Cfsm.Channel.receiver same).symm.trans sender).symm
        obtain ⟨after, moved, ok⟩ := ih (by simpa [prependMessage, different] using full) child input
        exact ⟨_, .underPending (.inr (fun same => different (by exact same ▸ rfl))) moved, ok⟩
      | pendingReceiver receiver visible child =>
        cases chosen
        by_cases same : tracked = fifoChannel channel
        · have matching : (actual, actualPayload) :: contents = (label, sorts) :: messages := by
            simpa only [prependMessage, ite_eq_left same] using full
          obtain ⟨nameEq, sortEq⟩ := Prod.mk.inj (List.cons.inj matching).1
          have sender : channel.sender = tracked.sender := (congrArg Cfsm.Channel.sender same).symm
          have ok := input.accepts_at_peer observe tracked.sender accepted functional (sender ▸ visible) List.mem_cons_self
          have channelEq : Global.channel event.communication = channel := by
            cases channel
            cases tracked
            cases same
            rfl
          have receive : StepWith sendPayload event (.branch (.pending channel 0) actual actualPayload next .nil) next := by
            rw [nameEq, sortEq, ← channelEq]
            exact .receive
          exact ⟨_, receive, nameEq ▸ sortEq ▸ ok⟩
        · have different : channel.sender ≠ tracked.sender := fun sender => same (same_channel sender receiver.symm)
          have nextInput := input.descend observe tracked.sender accepted functional different visible List.mem_cons_self
          obtain ⟨after, moved, ok⟩ := ih (by simpa [prependMessage, same] using full) child nextInput
          exact ⟨_, .underPending (.inr (fun equal => same (by exact equal ▸ rfl))) moved, ok⟩
      | pendingHidden _ receiver child =>
        cases chosen
        have different : tracked ≠ fifoChannel channel := fun same => receiver (congrArg Cfsm.Channel.receiver same)
        obtain ⟨after, moved, ok⟩ := ih (by simpa [prependMessage, different] using full) child input
        exact ⟨_, .underPending (.inr (fun same => different (by exact same ▸ rfl))) moved, ok⟩
  exact move fifo rfl projected input

/-- Every local receive of an associated context matches a global receive.
The local action advertises its accepted sorts and the global action carries
the projected FIFO head. -/
theorem AssociatedContext.match_receive {subsort : SortName → SortName → Prop} {Projected : Type}
    {projectionObserve : Observe (Fin n) Label SortName Projected}
    (localFunctional : observe.Functional) (projectionFunctional : projectionObserve.Functional)
    {global : R} {before after : TypingContext n Label SortName Endpoint}
    {event : FifoEvent n Label SortName} {fifos : Cfsm.Queues n (Label × List SortName)}
    {valid : Projected → Prop}
    (progress : ∀ state, valid state →
      ∃ head, projectionObserve state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (validProjection : ∀ {queue state}, Projects projectionObserve event.channel.receiver global queue state → valid state)
    (localPruning : ∀ {state}, before.endpoint event.channel.receiver = some state →
      ∃ tree, Prunes .send observe state tree)
    (distinct : ∀ {state head}, before.endpoint event.channel.receiver = some state → observe state head →
      (head.alternatives.map Alternative.label).Nodup)
    (fifosProject : QueueProjection global fifos)
    (associated : AssociatedContext subsort observe projectionObserve global before)
    (moved : ContextStep subsort observe event before after) (receiving : event.direction = .receive) :
    ∃ globalEvent residual, SubsortedStep subsort globalEvent global residual ∧
      EventSubtype subsort event globalEvent.toCfsm := by
  obtain ⟨senderType, senderQueue, _, expected, rest, senderProjects, _, inQueue, _, _⟩ :=
    associated.receive_projected_queue subsort observe projectionObserve moved receiving
  have consistent : fifos event.channel = (event.message.1, expected) :: rest :=
    (senderProjects.agrees_on_channel (fifosProject event.channel)).symm.trans inQueue
  have subject : event.subject = event.channel.receiver := by simp [Cfsm.Event.subject, receiving]
  have other : Async.peer event = event.channel.sender := by simp [Async.peer, receiving]
  have participates := associated.idleOutside.subject_participates subsort observe localFunctional moved
  rw [subject] at participates
  obtain ⟨current, queue, projection, entry, projects, _, refined⟩ :=
    associated.associated _ participates
  obtain ⟨source, _, atSource, _, _, visible, moves⟩ := moved.endpoints
  rw [subject] at atSource
  have currentSource : source = current.2 := by
    simpa [TypingContext.endpoint, entry] using atSource.symm
  subst source
  obtain ⟨tree, prunes⟩ := localPruning atSource
  rw [receiving, other] at moves
  cases moves with
  | choose offered =>
    have labels := distinct atSource visible
    have input := InputContext.of_subtype_receive projectionObserve event.channel.sender localFunctional
      progress refined visible prunes (validProjection projects)
    obtain ⟨residual, receive, allowed⟩ := projects.receive_of_fifo_head (sendPayload := PayloadSubsort subsort)
      projectionFunctional (consistent ▸ fifosProject event.channel) input
    obtain ⟨branch, present, sameLabel, payload⟩ := allowed
    have same := Alternative.eq_of_label labels present offered sameLabel.symm
    cases same
    exact ⟨receiveEvent event.channel event.message.1 expected, residual, receive,
      ⟨receiving, rfl, rfl, by simpa [receiveEvent, Event.toCfsm, receiving] using payload⟩⟩

end Mpst.Scoped.Async.Association
