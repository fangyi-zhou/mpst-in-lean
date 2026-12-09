import Mpst.Scoped.AsyncAssociation
import Mpst.Scoped.AsyncAssociationOutputContext
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Observe)
open Local.Async (OutputContext OutputContextWithin Prunes)

variable {n : Nat} {Label SortName Endpoint : Type}
variable {observe : Observe (Fin n) Label SortName Endpoint}
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Alt" => Alternative Label SortName Endpoint
local notation "Action" => Event (Fin n) Label SortName

private theorem channel_eq {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    (sender : message.sender = channel.sender) (receiver : message.receiver = channel.receiver) :
    Global.channel message = channel := by
  cases message
  cases channel
  cases sender
  cases receiver
  rfl

private theorem advance_all {related : R → Endpoint → Prop} {event : Action}
    {offered : List Alt} {branches : B} (matched : MenuMatches related offered branches)
    (advance : ∀ alt ∈ offered, ∀ {next index}, At alt.label alt.sorts next index branches →
      related next alt.next → ∃ after, SubsortedStep subsort event next after) :
    ∃ after, StepMenuWith (PayloadSubsort subsort) event false branches after := by
  induction matched with
  | nil => exact ⟨.nil, .nil⟩
  | cons enters _ ih =>
    obtain ⟨next, moved⟩ := advance _ List.mem_cons_self .here enters
    obtain ⟨tail, movedTail⟩ := ih (fun alt present {_ _} chosen related =>
      advance alt (List.mem_cons_of_mem _ present) (.there chosen) related)
    exact ⟨.cons _ _ next tail, .keep moved movedTail⟩

private theorem discard_all (subsort : SortName → SortName → Prop) (event : Action) :
    ∀ before : B, StepMenuWith (PayloadSubsort subsort) event true before .nil
  | .nil => .nil
  | .cons _ _ _ rest => .discard (discard_all subsort event rest)

private theorem advance_one {event : Action} {branches : B} {label : Label} {sorts : List SortName}
    {next after : R} {index : Nat} (chosen : At label sorts next index branches)
    (moved : SubsortedStep subsort event next after) :
    StepMenuWith (PayloadSubsort subsort) event true branches (.cons label sorts after .nil) := by
  induction chosen with
  | here => exact .keep moved (discard_all subsort event _)
  | there _ ih => exact .discard ih

private theorem BalancedWith.exposed_ready_child (reflexive : ∀ sort, subsort sort sort)
    {before first child : R} {channel : Channel (Fin n)} {firstLabel label : Label}
    {firstSorts sorts : List SortName} {rest : B} {index : Nat}
    (balanced : BalancedWith (PayloadSubsort subsort) before)
    (exposed : Term.Exposes before (.branch (.ready channel) firstLabel firstSorts first rest))
    (chosen : At label sorts child index (.cons firstLabel firstSorts first rest)) :
    BalancedWith (PayloadSubsort subsort) child := by
  let message : Communication (Fin n) Label SortName :=
    ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
  have send : SubsortedStep subsort ⟨.send, message⟩ before (.branch (.pending channel 0) label sorts child .nil) :=
    .of_exposes exposed (.send chosen (ListRelated.refl reflexive sorts))
  have receive : SubsortedStep subsort ⟨.receive, message⟩ (.branch (.pending channel 0) label sorts child .nil) child :=
    .receive
  exact fun {_ _} run role present => balanced (.cons send (.cons receive run)) role present

private theorem BalancedWith.exposed_pending_child
    {before next : R} {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
    (balanced : BalancedWith (PayloadSubsort subsort) before)
    (exposed : Term.Exposes before (.branch (.pending channel 0) label sorts next .nil)) :
    BalancedWith (PayloadSubsort subsort) next :=
  let message : Communication (Fin n) Label SortName :=
    ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
  balanced.step (show SubsortedStep subsort ⟨.receive, message⟩ before next from .of_exposes exposed .receive)

variable [DecidableEq Label]

private theorem Projects.has_output_participant (functional : observe.Functional)
    {role peer : Fin n} {label : Label} {sorts : List SortName} {bound : Nat}
    {before : R} {queue : Q} {endpoint : Endpoint}
    (projected : Projects observe role before queue endpoint)
    (context : OutputContextWithin subsort observe peer label sorts bound endpoint) :
    hasParticipant role before = true := by
  have active : hasActingParticipant role before = true :=
    Bool.eq_true_of_ne_false fun inactive =>
      context.excludes_end subsort observe peer label sorts functional (projected.heads.1 inactive)
  simp [hasParticipant_split, active]

/-- A finite selected-output context determines an enabled global send
with its actual payload. At hidden interactions the finite participant
depth decreases, even when the local output context stays the same. -/
theorem Projects.send_of_output_context (functional : observe.Functional)
    (reflexive : ∀ sort, subsort sort sort) {message : Communication (Fin n) Label SortName}
    {before : R} {queue : Q} {endpoint : Endpoint} {bound : Nat}
    (balanced : BalancedWith (PayloadSubsort subsort) before)
    (projected : Projects observe message.sender before queue endpoint)
    (context : OutputContextWithin subsort observe message.receiver message.label message.payloads bound endpoint) :
    ∃ after, SubsortedStep subsort ⟨.send, message⟩ before after := by
  let event : Action := ⟨.send, message⟩
  let HasOutput := OutputContextWithin subsort observe message.receiver message.label message.payloads
  let Enabled (bound depth : Nat) :=
    ∀ {before : R} {queue : Q} {endpoint : Endpoint},
      participantDepth message.sender before = some depth →
      BalancedWith (PayloadSubsort subsort) before →
      Projects observe message.sender before queue endpoint →
      HasOutput bound endpoint →
      ∃ after, SubsortedStep subsort event before after
  have enabled : ∀ bound depth, Enabled bound depth := by
    intro bound
    induction bound using Nat.strongRecOn with
    | ind bound lessVisible =>
      intro depth
      induction depth using Nat.strongRecOn with
      | ind depth lessHidden =>
        intro before queue endpoint defined balanced projected output
        have visibleChild {prior : Nat} (small : prior < bound) {child : R} {q : Q} {localType : Endpoint}
            (balanced : BalancedWith (PayloadSubsort subsort) child)
            (projected : Projects observe message.sender child q localType) (output : HasOutput prior localType) :
            ∃ after, SubsortedStep subsort event child after := by
          obtain ⟨depth, defined⟩ := balanced .empty _ (projected.has_output_participant functional output)
          exact lessVisible prior small depth defined balanced projected output
        obtain ⟨_, _, head, exposes, projection⟩ := projected.heads
        obtain ⟨headDepth, depthAtHead, bounded⟩ := participantDepth_exposes message.sender exposes depth defined
        suffices ∃ after, SubsortedStep subsort event head after by
          obtain ⟨after, moved⟩ := this
          exact ⟨after, .of_exposes exposes moved⟩
        cases projection with
        | «end» visible =>
          exact (output.excludes_end subsort observe _ _ _ functional visible).elim
        | readyActive participant visible order paired =>
          cases participant with
          | readySend sender =>
            cases output with
            | output seen present sameLabel payload =>
              obtain ⟨_, peer, rfl, rfl⟩ := Local.Head.choice.inj (functional seen visible)
              obtain ⟨_, _, chosen, _⟩ := MenuMatches.at_alternative paired (order.mem_iff.mp present)
              rw [← channel_eq sender peer]
              exact ⟨_, .send (by simpa only [sameLabel] using chosen) payload⟩
            | input seen _ => cases functional seen visible
            | otherOutput different seen present output =>
              cases functional seen visible
              obtain ⟨_, _, chosen, child⟩ := MenuMatches.at_alternative paired (order.mem_iff.mp present)
              obtain ⟨_, moved⟩ := visibleChild (Nat.lt_succ_self _) (balanced.exposed_ready_child reflexive exposes chosen)
                child output
              exact ⟨_, .anticipateSend sender different (advance_one chosen moved)⟩
          | readyReceive receiver =>
            cases output with
            | output seen _ _ _ | otherOutput _ seen _ _ => cases functional seen visible
            | input seen children =>
              cases functional seen visible
              obtain ⟨after, moved⟩ := advance_all paired (fun alt present {_ _} chosen child =>
                visibleChild (Nat.lt_succ_self _) (balanced.exposed_ready_child reflexive exposes chosen)
                  child (children alt (order.mem_iff.mpr present)))
              cases moved with
              | keep first tail =>
                exact ⟨_, .underReady (fun equal => ‹Channel (Fin n)›.distinct (equal.symm.trans receiver))
                  (.keep first tail)⟩
        | readyHidden sender receiver paired merged =>
          obtain ⟨after, moved⟩ := advance_all paired (fun alt present {_ _} chosen child => by
            have childOutput := output.of_halfSupertype subsort observe _ _ _ functional
              (merged.lower (List.mem_map_of_mem present))
            obtain ⟨childDepth, childDefined, small⟩ := participantDepth_ready_child sender receiver
              (child.has_output_participant functional childOutput) chosen depthAtHead
            exact lessHidden childDepth (Nat.lt_of_lt_of_le small bounded) childDefined
              (balanced.exposed_ready_child reflexive exposes chosen) child childOutput)
          cases moved with
          | keep first tail =>
            exact ⟨_, .underReady sender (.keep first tail)⟩
        | pendingSender sender _ child =>
          obtain ⟨childDepth, childDefined, small⟩ := participantDepth_pending_child
            (fun equal => ‹Channel (Fin n)›.distinct (sender.symm.trans equal))
            (child.has_output_participant functional output) depthAtHead
          obtain ⟨after, moved⟩ := lessHidden childDepth (Nat.lt_of_lt_of_le small bounded) childDefined
            (balanced.exposed_pending_child exposes) child output
          exact ⟨_, .underPending (.inl rfl) moved⟩
        | pendingHidden _ receiver child =>
          obtain ⟨childDepth, childDefined, small⟩ := participantDepth_pending_child receiver
            (child.has_output_participant functional output) depthAtHead
          obtain ⟨after, moved⟩ := lessHidden childDepth (Nat.lt_of_lt_of_le small bounded) childDefined
            (balanced.exposed_pending_child exposes) child output
          exact ⟨_, .underPending (.inl rfl) moved⟩
        | pendingReceiver receiver visible child =>
          cases output with
          | output seen _ _ _ | otherOutput _ seen _ _ => cases functional seen visible
          | input seen children =>
            cases functional seen visible
            obtain ⟨after, moved⟩ := visibleChild (Nat.lt_succ_self _) (balanced.exposed_pending_child exposes)
              child (children _ List.mem_cons_self)
            exact ⟨_, .underPending (.inl rfl) moved⟩
  obtain ⟨depth, defined⟩ := balanced .empty _ (projected.has_output_participant functional context)
  exact enabled bound depth defined balanced projected context

/-- The send of an associated context can be matched by a variance-aware
global step with the same label and actual payload. -/
theorem AssociatedContext.match_send {LocalType : Type}
    {localObserve : Observe (Fin n) Label SortName LocalType}
    (localFunctional : localObserve.Functional) (projectionFunctional : observe.Functional)
    (reflexive : ∀ sort, subsort sort sort)
    {global : R} {before after : TypingContext n Label SortName LocalType}
    {event : FifoEvent n Label SortName} {valid : Endpoint → Prop}
    (progress : ∀ state, valid state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, valid alt.next)
    (validProjection : ∀ {queue state}, Projects observe event.channel.sender global queue state → valid state)
    (localPruning : ∀ {state}, after.endpoint event.channel.sender = some state → ∃ tree, Prunes .send localObserve state tree)
    (balanced : BalancedWith (PayloadSubsort subsort) global)
    (associated : AssociatedContext subsort localObserve observe global before)
    (moved : ContextStep subsort localObserve event before after) (sending : event.direction = .send) :
    ∃ residual, SubsortedStep subsort (Event.ofCfsm event) global residual := by
  have subject : event.subject = event.channel.sender := by simp [Cfsm.Event.subject, sending]
  have other : Async.peer event = event.channel.receiver := by simp [Async.peer, sending]
  have present := associated.idleOutside.subject_participates subsort localObserve localFunctional moved
  rw [subject] at present
  obtain ⟨current, queue, projected, entry, projects, _, refines⟩ :=
    associated.associated _ present
  obtain ⟨source, next, atSource, atNext, sends⟩ := moved.endpoints
  rw [subject] at atSource atNext
  have currentSource : source = current.2 := by
    simpa [TypingContext.endpoint, entry] using atSource.symm
  subst source
  obtain ⟨tree, pruning⟩ := localPruning atNext
  rw [sending, other] at sends
  have matching := OutputContext.of_selected_send subsort observe _ _ _ progress refines
    sends pruning (validProjection projects)
  obtain ⟨_, bounded⟩ := matching.exists_bound subsort observe _ _ _
  have step := projects.send_of_output_context projectionFunctional reflexive (message := (Event.ofCfsm event).communication)
    balanced bounded
  simpa only [Event.ofCfsm, sending] using step

end Mpst.Scoped.Async.Association
