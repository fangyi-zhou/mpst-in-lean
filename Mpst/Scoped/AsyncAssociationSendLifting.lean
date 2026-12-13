import Mpst.Scoped.AsyncAssociationBoundedOutput
import Mpst.Scoped.AsyncAssociationSendMerge
import Mpst.Scoped.AsyncAssociationSendProjection

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Head HalfSub Includes ObservedStep)
open Local.Async (AsyncSubSubsort Prunes RejectsOutputMatch SelectedOutputMatch SendContextWith SendContextWithin SyncSubSubsort Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Alt" => Alternative Label SortName T
local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Below" => HalfSub Tree.observes Tree.observes

private def appends (message : Communication (Fin n) Label SortName) (queue : Q) : Q :=
  queue ++ [(message.receiver, (message.label, message.payloads))]

private theorem send_visible_to_candidate {message : Communication (Fin n) Label SortName}
    {channel : Channel (Fin n)} {direction : Direction} {peer : Fin n} {queue : Q}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    {oldFirst chosenFirst : Alt} {oldRest chosenRest menu : List Alt} {candidate : T} {next : Alt → T}
    (visible : VisibleTo message.sender (.ready channel) direction peer)
    (order : (oldFirst :: oldRest).Perm menu)
    (paired : MenuMatches (fun state type => Projects Tree.observes message.sender state queue type) menu (.cons label sorts first rest))
    (distinct : ((oldFirst :: oldRest).map Alternative.label).Nodup)
    (allInputs : direction = .receive → chosenFirst :: chosenRest = oldFirst :: oldRest)
    (subset : ∀ alt ∈ chosenFirst :: chosenRest, alt ∈ oldFirst :: oldRest)
    (differentOutputs : direction = .send → message.receiver ≠ peer)
    (seen : Tree.observes candidate (.choice direction peer (chosenFirst.map (fun _ => next chosenFirst))
      (chosenRest.map fun alt => alt.map (fun _ => next alt))))
    (advance : ∀ alt ∈ chosenFirst :: chosenRest,
      ∀ {child index}, At alt.label alt.sorts child index (.cons label sorts first rest) →
        Projects Tree.observes message.sender child queue alt.next →
        ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
          Projects Tree.observes message.sender residual (appends message queue) updated ∧
          updated.DistinctLabels ∧ Below (next alt) updated) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest) residual ∧
      Projects Tree.observes message.sender residual (appends message queue) updated ∧
      updated.DistinctLabels ∧ Below candidate updated := by
  let keep (alt : Alt) := alt ∈ chosenFirst :: chosenRest
  let allowDiscard := decide (direction = .send)
  have keepAll : allowDiscard = false → ∀ alt ∈ menu, keep alt := by
    intro all alt present
    cases direction with
    | receive =>
      change alt ∈ chosenFirst :: chosenRest
      rw [allInputs rfl]
      exact order.mem_iff.mpr present
    | send => simp [allowDiscard] at all
  have supported : ∀ alt, keep alt → alt ∈ menu := fun alt chosen => order.mem_iff.mp (subset alt chosen)
  have moves : ∀ alt ∈ menu, keep alt →
      ∀ {child index}, At alt.label alt.sorts child index (.cons label sorts first rest) →
        Projects Tree.observes message.sender child queue alt.next →
        ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
          Projects Tree.observes message.sender residual (appends message queue) updated ∧
          (keep alt ∧ updated.DistinctLabels ∧ Below (next alt) updated) := by
    intro alt _ chosen child index selected projected
    obtain ⟨residual, updated, step, projects, valid, below⟩ := advance alt chosen selected projected
    exact ⟨residual, updated, step, projects, chosen, valid, below⟩
  obtain ⟨newMenu, moved, retained, nonempty⟩ := RetainedMenu.advance (canDiscard := allowDiscard)
    (discarded := fun alt => ¬ keep alt) keep paired keepAll moves (fun _ _ rejected => rejected)
  cases newMenu with
  | nil => exact (nonempty ⟨chosenFirst, supported _ List.mem_cons_self, List.mem_cons_self⟩ rfl).elim
  | cons keptLabel keptSorts continuation keptRest =>
    obtain ⟨pairs, inOrder, _, projects, compared, rejected⟩ := retained
    cases pairs with
    | nil => cases projects
    | cons kept more =>
      let original := (chosenFirst :: chosenRest).map (fun alt => alt.map (fun _ => next alt))
      let updated := (kept :: more).map updateAlternative
      let head := Head.choice direction peer (updateAlternative kept) (more.map updateAlternative)
      have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
      have backward : Includes (fun b a => Below a b) updated original := by
        intro alt member
        change alt ∈ (kept :: more).map updateAlternative at member
        obtain ⟨pair, pairMember, rfl⟩ := List.mem_map.mp member
        obtain ⟨chosen, _, subtype⟩ := compared pair pairMember
        exact ⟨pair.1.map (fun _ => next pair.1), List.mem_map_of_mem chosen, rfl, rfl, subtype⟩
      have forward : Includes Below original updated := by
        intro alt member
        change alt ∈ (chosenFirst :: chosenRest).map (fun original : Alt => original.map (fun _ => next original)) at member
        obtain ⟨branch, chosen, rfl⟩ := List.mem_map.mp member
        have found : branch ∈ (kept :: more).map Prod.fst := Classical.byContradiction (fun absent =>
          rejected branch (supported branch chosen) absent chosen)
        obtain ⟨pair, pairMember, rfl⟩ := List.mem_map.mp found
        exact ⟨updateAlternative pair, List.mem_map_of_mem pairMember, rfl, rfl, (compared pair pairMember).2.2⟩
      have labels : (updated.map Alternative.label).Nodup := by
        have distinctKept := (inOrder.map Alternative.label).nodup ((order.map Alternative.label).nodup_iff.mp distinct)
        simpa [updated, updateAlternative, Alternative.map, List.map_map, Function.comp_def] using distinctKept
      have valid : (Tree.graft head).DistinctLabels := by
        refine Tree.DistinctLabels.of_head shown labels ?_
        intro alt present
        obtain ⟨pair, member, rfl⟩ := List.mem_map.mp (show alt ∈ updated from present)
        exact (compared pair member).2.1
      refine ⟨_, Tree.graft head, ?_, Projects.of_visible_ready visible shown (.refl _) projects, valid, ?_⟩
      · cases visible with
        | readySend sender => exact .anticipateSend sender (differentOutputs rfl) moved
        | readyReceive receiver =>
          have notSender : message.sender ≠ channel.sender := fun same => channel.distinct (same.symm.trans receiver)
          change StepMenuWith (PayloadSubsort subsort) (Event.mk .send message) false _ _ at moved
          cases moved with
          | keep first rest => exact .underReady notSender (.keep first rest)
      · apply HalfSub.of_heads seen shown
        cases direction with
        | send => exact .send forward backward
        | receive => exact .receive backward

omit [DecidableEq Label] in
private theorem fifo_at_exposed_head {global head : R} {tracked : Cfsm.Channel n} {messages : List (Label × List SortName)}
    (exposed : Term.Exposes global head) (fifo : ChannelProjection tracked global messages) :
    ChannelProjection tracked head messages := by
  induction exposed generalizing messages with
  | «end» | branch => exact fifo
  | unfold _ ih =>
    cases fifo with
    | mu source => exact ih (initial_unfold source ▸ initial_projects_channel tracked source.unfold)

omit [DecidableEq Label] in
private theorem pending_fifos {tracked : Cfsm.Channel n} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {next : R} {messages : List (Label × List SortName)}
    (fifo : ChannelProjection tracked (.branch (.pending channel 0) label sorts next .nil) messages) :
    ∃ messages', ChannelProjection tracked next messages' := by
  cases fifo with
  | pending selected continues =>
    cases selected
    exact ⟨_, continues⟩

private theorem project_cut_participant {message : Communication (Fin n) Label SortName}
    {global : R} {queue : Q} {endpoint candidate : T}
    {height : Nat} {history : List Act} {canReject : List Act → T → Prop}
    (projected : Projects Tree.observes message.sender global queue endpoint)
    (cut : SendContextWithin subsort Tree.observes message.receiver message.label message.payloads canReject
      height history endpoint candidate) : hasParticipant message.sender global = true := by
  have active : hasActingParticipant message.sender global = true := by
    apply Bool.eq_true_of_ne_false
    intro inactive
    have ended := projected.heads.1 inactive
    cases cut with
    | send seen _ _ _ _ | earlierInput _ seen _ _ | earlierOutput _ _ seen _ _ _ _ =>
      cases Tree.observes_functional seen ended
  simp [hasParticipant_split, active]

omit [DecidableEq Label] in
private theorem send_channel_eq {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    (sender : message.sender = channel.sender) (receiver : message.receiver = channel.receiver) :
    Global.channel message = channel := by
  cases message
  cases channel
  cases sender
  cases receiver
  rfl

/-- Lift a supplied finite cancellation through any nesting of global
choices and pending messages. Visible choices decrease the cancellation
height, and hidden interactions decrease the sender's participant depth. -/
theorem Projects.send_of_cancellation_within
    (reflexive : ∀ sort, subsort sort sort)
    {message : Communication (Fin n) Label SortName} {global : R}
    {queue : Q} {endpoint candidate : T} {height : Nat} {history : List Act} {canReject : List Act → T → Prop}
    {messages : List (Label × List SortName)}
    (projected : Projects Tree.observes message.sender global queue endpoint)
    (cut : SendContextWithin subsort Tree.observes message.receiver message.label message.payloads canReject
      height history endpoint candidate)
    (validCandidate : candidate.DistinctLabels)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : ChannelProjection (Event.mk .send message).toCfsm.channel global messages) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      Projects Tree.observes message.sender residual (appends message queue) updated ∧
      updated.DistinctLabels ∧ Below candidate updated := by
  let event := Event.mk .send message
  let Cancellation := SendContextWithin subsort Tree.observes message.receiver message.label message.payloads
  let Result (global : R) (queue : Q) (candidate : T) :=
    ∃ residual updated, SubsortedStep subsort event global residual ∧
      Projects Tree.observes message.sender residual (appends message queue) updated ∧
      updated.DistinctLabels ∧ Below candidate updated
  let Enabled (height depth : Nat) :=
    ∀ {global : R} {queue : Q} {endpoint candidate : T} {history : List Act} {canReject : List Act → T → Prop}
      {messages : List (Label × List SortName)},
      participantDepth message.sender global = some depth →
      Projects Tree.observes message.sender global queue endpoint →
      Cancellation canReject height history endpoint candidate → candidate.DistinctLabels →
      global.distinctLabels → BalancedWith (PayloadSubsort subsort) global →
      ChannelProjection event.toCfsm.channel global messages → Result global queue candidate
  have lift : ∀ height depth, Enabled height depth := by
    intro height
    induction height using Nat.strongRecOn with
    | ind height lessVisible =>
      intro depth
      induction depth using Nat.strongRecOn with
      | ind depth lessHidden =>
        intro global queue endpoint candidate history canReject messages defined projected cut valid distinct balanced fifo
        obtain ⟨_, _, head, exposed, view⟩ := projected.heads
        obtain ⟨_, headDepth, bounded⟩ := participantDepth_exposes message.sender exposed depth defined
        have headFifo := fifo_at_exposed_head exposed fifo
        have headDistinct := exposed.distinctLabels distinct
        have visibleChild {prior : Nat} (small : prior < height) {child : R} {queue : Q} {localType target : T}
            {trace : List Act} {deny : List Act → T → Prop} {messages}
            (projects : Projects Tree.observes message.sender child queue localType)
            (cut : Cancellation deny prior trace localType target) (valid : target.DistinctLabels)
            (unique : child.distinctLabels) (balance : BalancedWith (PayloadSubsort subsort) child)
            (fifo : ChannelProjection event.toCfsm.channel child messages) : Result child queue target := by
          obtain ⟨childDepth, defined⟩ := balance .empty _ (project_cut_participant projects cut)
          exact lessVisible prior small childDepth defined projects cut valid unique balance fifo
        have invisiblePending {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
            {child : R} {tail : Q} {d : Nat}
            (exposed : Term.Exposes global (.branch (.pending channel 0) label sorts child .nil))
            (shownDepth : participantDepth message.sender (.branch (.pending channel 0) label sorts child .nil) = some d)
            (depthBound : d ≤ depth)
            (shownDistinct : (.branch (.pending channel 0) label sorts child .nil : R).distinctLabels)
            (shownFifo : ChannelProjection event.toCfsm.channel (.branch (.pending channel 0) label sorts child .nil) messages)
            (otherReceiver : message.sender ≠ channel.receiver)
            (projects : Projects Tree.observes message.sender child tail endpoint) : Result child tail candidate := by
          obtain ⟨childDepth, found, smaller⟩ := participantDepth_pending_child otherReceiver
            (project_cut_participant projects cut) shownDepth
          have childBalance : BalancedWith (PayloadSubsort subsort) child := balanced.exposed_pending_child exposed
          have childDistinct := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shownDistinct).1).2
          obtain ⟨_, childFifo⟩ := pending_fifos shownFifo
          exact lessHidden childDepth (Nat.lt_of_lt_of_le smaller depthBound) found projects cut valid
            childDistinct childBalance childFifo
        suffices Result head queue candidate by
          obtain ⟨residual, updated, moved, projects, valid, compared⟩ := this
          exact ⟨residual, updated, .of_exposes exposed moved, projects, valid, compared⟩
        cases view with
        | «end» ended =>
          cases cut with
          | send seen _ _ _ _ | earlierInput _ seen _ _ | earlierOutput _ _ seen _ _ _ _ =>
            cases Tree.observes_functional seen ended
        | readyActive participant seen order paired =>
          rename_i direction localFirst localRest glabel gsorts first rest channel peer menu
          have oldLabels : ((localFirst :: localRest).map Alternative.label).Nodup :=
            (order.map Alternative.label).nodup_iff.mpr
              (paired.labels.symm ▸ of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp headDistinct).1).1)
          have branchesDistinct : (Branches.cons glabel gsorts first rest).distinctAlternatives :=
            Bool.and_eq_true_iff.mpr
              ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp headDistinct).1).2, (Bool.and_eq_true_iff.mp headDistinct).2⟩
          cases headFifo with
          | ready isEmpty firstFifo restFifos =>
            have descend {prior : Nat} (small : prior < height) {alt : Alt} {child : R} {index : Nat} {target : T}
                {trace : List Act} {deny : List Act → T → Prop}
                (selected : At alt.label alt.sorts child index (.cons glabel gsorts first rest))
                (projects : Projects Tree.observes message.sender child queue alt.next)
                (witness : Cancellation deny prior trace alt.next target) (targetValid : target.DistinctLabels) :
                Result child queue target :=
              visibleChild small projects witness targetValid (selected.distinctLabels branchesDistinct)
                (balanced.exposed_ready_child (ListRelated.refl reflexive) exposed selected)
                ((AlternativesProjection.cons firstFifo restFifos).at selected)
            cases participant with
            | readySend sender =>
              cases cut with
              | @send _ _ _ _ picked _ cutSeen _ offered tagged payload =>
                obtain ⟨_, samePeer, rfl, rfl⟩ := Local.Head.choice.inj (Tree.observes_functional cutSeen seen)
                have sameChannel := send_channel_eq sender samePeer
                subst channel
                obtain ⟨child, _, selected, continues⟩ := MenuMatches.at_alternative paired (order.mem_iff.mp offered)
                have moves : SubsortedStep subsort event (.branch (.ready (Global.channel message)) glabel gsorts first rest)
                    (.branch (.pending (Global.channel message) 0) message.label message.payloads child .nil) :=
                  .send (tagged ▸ selected) payload
                have empty : messagesFor message.receiver queue = [] :=
                  (projected.agrees_on_channel fifo).trans (isEmpty rfl)
                refine ⟨_, _, moves, .of_head ?_ ?_ .branch
                  (.pendingSender rfl (append_eq_cons_of_empty_fifo empty) continues), valid, ?_⟩
                · intro inactive
                  exact continues.heads.1 (by simpa [hasActingParticipant_pending, Global.channel, message.distinct] using inactive)
                · intro impossible
                  simp [hasQueuedSender_pending, Global.channel] at impossible
                · exact HalfSub.refl (invariant := fun _ => True)
                    (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩) trivial
              | earlierInput _ cutSeen _ _ => cases Tree.observes_functional cutSeen seen
              | earlierOutput next different cutSeen updated subset children _ =>
                cases Tree.observes_functional cutSeen seen
                apply send_visible_to_candidate (.readySend sender) order paired oldLabels
                  (fun impossible => nomatch impossible) subset (fun _ => different) updated
                intro alt present _ _ selected projects
                exact descend (Nat.lt_succ_self _) selected projects (children alt present)
                  ((valid.heads updated).2 (alt.map (fun _ => next alt))
                    (List.mem_map_of_mem (f := fun child => child.map (fun _ => next child)) present))
            | readyReceive receiver =>
              cases cut with
              | send cutSeen _ _ _ _ | earlierOutput _ _ cutSeen _ _ _ _ => cases Tree.observes_functional cutSeen seen
              | earlierInput next cutSeen updated children =>
                cases Tree.observes_functional cutSeen seen
                apply send_visible_to_candidate (.readyReceive receiver) order paired oldLabels
                  (fun _ => rfl) (fun _ present => present) (fun impossible => nomatch impossible) updated
                intro alt present _ _ selected projects
                exact descend (Nat.lt_succ_self _) selected projects (children alt present)
                  ((valid.heads updated).2 (alt.map (fun _ => next alt))
                    (List.mem_map_of_mem (f := fun child => child.map (fun _ => next child)) present))
        | readyHidden sender receiver paired merged =>
          cases headFifo with
          | ready _ first tail =>
            refine Projects.send_through_hidden_ready_within sender receiver paired merged cut valid ?_
            intro alt present child index chosen projects target restricted targetValid
            obtain ⟨childDepth, childDefined, small⟩ := participantDepth_ready_child sender receiver
              (project_cut_participant projects restricted) chosen headDepth
            have childBalanced : BalancedWith (PayloadSubsort subsort) child :=
              balanced.exposed_ready_child (ListRelated.refl reflexive) exposed chosen
            have childFifo := (AlternativesProjection.cons first tail).at chosen
            have childUnique := chosen.distinctLabels (Bool.and_eq_true_iff.mpr
              ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp headDistinct).1).2, (Bool.and_eq_true_iff.mp headDistinct).2⟩)
            exact lessHidden childDepth (Nat.lt_of_lt_of_le small bounded) childDefined projects restricted targetValid
              childUnique childBalanced childFifo
        | pendingSender sender queued child =>
          have other : message.sender ≠ (‹Channel (Fin n)›).receiver := fun equal =>
            (‹Channel (Fin n)›).distinct (sender.symm.trans equal)
          obtain ⟨residual, updated, moved, projected, validAfter, compared⟩ :=
            invisiblePending exposed headDepth bounded headDistinct headFifo other child
          refine ⟨_, updated, .underPending (.inl rfl) moved,
            .of_head ?_ ?_ .branch (.pendingSender sender (queued.snoc _) projected), validAfter, compared⟩
          · intro inactive
            exact projected.heads.1 (by simpa [hasActingParticipant_pending, other] using inactive)
          · intro impossible
            simp [hasQueuedSender_pending, sender] at impossible
        | pendingReceiver receiver seen child =>
          rename_i label sorts continuation first channel
          cases cut with
          | send visible _ _ _ _ | earlierOutput _ _ visible _ _ _ _ => cases Tree.observes_functional visible seen
          | earlierInput next old updated children =>
            cases Tree.observes_functional old seen
            let alt : Alt := ⟨label, sorts, continuation⟩
            let nextType := next alt
            have validNext := (valid.heads updated).2 ⟨label, sorts, nextType⟩ List.mem_cons_self
            have childBalance : BalancedWith (PayloadSubsort subsort) first := balanced.exposed_pending_child exposed
            have childDistinct := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp headDistinct).1).2
            obtain ⟨_, childFifo⟩ := pending_fifos headFifo
            obtain ⟨residual, updatedType, moved, projected, validAfter, compared⟩ :=
              visibleChild (Nat.lt_succ_self _) child (children alt List.mem_cons_self) validNext
                childDistinct childBalance childFifo
            let newHead := Head.choice .receive channel.sender ⟨label, sorts, updatedType⟩ []
            have shown : Tree.observes (Tree.graft newHead) newHead := Tree.head_graft _
            have sender : message.sender ≠ channel.sender := fun equal => channel.distinct (equal.symm.trans receiver)
            refine ⟨_, Tree.graft newHead, .underPending (.inl rfl) moved,
              .of_head ?_ ?_ .branch (.pendingReceiver receiver shown projected),
              Tree.DistinctLabels.of_head shown (by simp [newHead, Head.alternatives]) ?_,
              HalfSub.of_heads updated shown (.receive ?_)⟩
            · intro impossible
              simp [hasActingParticipant_pending, receiver] at impossible
            · intro empty
              exact projected.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
            · intro picked member
              obtain rfl := List.mem_singleton.mp member
              exact validAfter
            · intro picked member
              obtain rfl := List.mem_singleton.mp member
              exact ⟨_, List.mem_cons_self, rfl, rfl, compared⟩
        | pendingHidden sender receiver child =>
          obtain ⟨residual, updated, moved, projected, validAfter, compared⟩ :=
            invisiblePending exposed headDepth bounded headDistinct headFifo receiver child
          refine ⟨_, updated, .underPending (.inl rfl) moved,
            .of_head ?_ ?_ .branch (.pendingHidden sender receiver projected), validAfter, compared⟩
          · intro inactive
            exact projected.heads.1 (by simpa [hasActingParticipant_pending, receiver] using inactive)
          · intro empty
            exact projected.heads.2.1 (by simpa [hasQueuedSender_pending, sender] using empty)
  obtain ⟨depth, defined⟩ := balanced .empty _ (project_cut_participant projected cut)
  exact lift height depth defined projected cut validCandidate distinct balanced fifo

/-- Lift a cancellation without an explicit height annotation. -/
theorem Projects.send_of_cancellation
    (reflexive : ∀ sort, subsort sort sort)
    {message : Communication (Fin n) Label SortName} {global : R}
    {queue : Q} {endpoint candidate : T} {history : List Act} {canReject : List Act → T → Prop}
    {messages : List (Label × List SortName)}
    (projected : Projects Tree.observes message.sender global queue endpoint)
    (cut : SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject
      history endpoint candidate)
    (validCandidate : candidate.DistinctLabels)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : ChannelProjection (Event.mk .send message).toCfsm.channel global messages) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      Projects Tree.observes message.sender residual (appends message queue) updated ∧
      updated.DistinctLabels ∧ Below candidate updated := by
  obtain ⟨_, bounded⟩ := cut.exists_bound
  exact projected.send_of_cancellation_within reflexive bounded validCandidate distinct balanced fifo

/-- A cancellation and its local continuation comparison determine a
matching global step preserving the whole associated context. -/
theorem AssociatedContext.send_complete_of_cancellation_subtype
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Local.Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional)
    {message : Communication (Fin n) Label SortName} {global : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree)
    (choose : ∀ {queue endpoint source continuation},
      Projects Tree.observes message.sender global queue endpoint →
      AsyncSubSubsort subsort observe Tree.observes source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      after.endpoint message.sender = some continuation →
      ∃ candidate canReject,
        SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject [] endpoint candidate ∧
        candidate.DistinctLabels ∧ AsyncSubSubsort subsort observe Tree.observes continuation candidate) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  have subject : hasParticipant message.sender global = true :=
    IdleOutside.subject_participates subsort observe functional associated.idleOutside moved
  obtain ⟨entry, queue, endpoint, atEntry, projected, queueSubtype, typed⟩ := associated.associated message.sender subject
  obtain ⟨source, continuation, atSource, atNext, sends⟩ := moved.endpoints
  change before.endpoint message.sender = some source at atSource
  change after.endpoint message.sender = some continuation at atNext
  have current : source = entry.2 := by simpa [TypingContext.endpoint, atEntry] using atSource.symm
  subst source
  obtain ⟨candidate, canReject, cut, valid, residualSubtype⟩ := choose projected typed sends atNext
  obtain ⟨residual, updated, step, projectedAfter, _, compared⟩ :=
    projected.send_of_cancellation reflexive cut valid distinct balanced (fifo _)
  have refined := residualSubtype.transport_right subsort Tree.observes_functional transitive
    (SyncSubSubsort.of_sync subsort reflexive compared.sync)
  have sender := RoleAssociated.of_send reflexive moved atEntry atNext queueSubtype projectedAfter .refl refined
  exact ⟨residual, step, associated.send_preserves_of_sender reflexive transitive moved step distinct balanced fifo afterPrunes sender⟩

/-- A supplied cancellation with rejection witnesses yields a matching
global step and preserves the whole associated context. -/
theorem AssociatedContext.send_complete_of_cancellation
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Local.Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional)
    {message : Communication (Fin n) Label SortName} {global : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree)
    (choose : ∀ {queue endpoint source continuation},
      Projects Tree.observes message.sender global queue endpoint →
      AsyncSubSubsort subsort observe Tree.observes source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      ∃ candidate canReject,
        SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject [] endpoint candidate ∧
        candidate.DistinctLabels ∧
        ∀ leftTree, Prunes .send observe continuation leftTree → ∀ history state, canReject history state →
          ∃ root, Prunes .receive Tree.observes state root ∧
            RejectsOutputMatch subsort message.receiver message.label message.payloads leftTree history root) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  apply associated.send_complete_of_cancellation_subtype reflexive transitive functional moved distinct balanced fifo afterPrunes
  intro _ _ _ _ projected typed sends _
  obtain ⟨candidate, canReject, cut, valid, blocking⟩ := choose projected typed sends
  refine ⟨candidate, canReject, cut, valid, ?_⟩
  exact cut.residual_subtype subsort Tree.observes message.receiver message.label message.payloads
    Tree.observes_functional (valid := fun _ => True) (fun tree _ => ⟨tree.head, rfl, fun _ _ => trivial⟩)
    typed sends (fun tree pruned history state rejected _ => blocking tree pruned history state rejected) trivial

/-- A bound shared by all SO/SI matches suffices for send correspondence
and residual association. -/
theorem AssociatedContext.send_complete_of_bounded_matches
    (reflexive : ∀ sort, subsort sort sort) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {Endpoint : Type} {observe : Local.Observe (Fin n) Label SortName Endpoint}
    (functional : observe.Functional)
    {message : Communication (Fin n) Label SortName} {global : R}
    {before after : TypingContext n Label SortName Endpoint} {queues : Cfsm.Queues n (Label × List SortName)}
    (associated : AssociatedContext subsort observe Tree.observes global before)
    (moved : ContextStep subsort observe (Event.mk .send message).toCfsm before after)
    (distinct : global.distinctLabels) (balanced : BalancedWith (PayloadSubsort subsort) global)
    (fifo : QueueProjection global queues)
    (afterPrunes : ∀ {role entry}, after role = some entry → ∃ tree, Prunes .send observe entry.2 tree)
    (choose : ∀ {queue endpoint source continuation},
      Projects Tree.observes message.sender global queue endpoint →
      AsyncSubSubsort subsort observe Tree.observes source endpoint →
      ObservedStep observe .send message.receiver message.label message.payloads source continuation →
      ∃ height, ∀ leftTree, Prunes .send observe continuation leftTree →
        ∀ rightTree, Prunes .receive Tree.observes endpoint rightTree →
          SelectedOutputMatch subsort message.receiver message.label message.payloads (· < height) leftTree rightTree) :
    ∃ residual, SubsortedStep subsort ⟨.send, message⟩ global residual ∧
      AssociatedContext subsort observe Tree.observes residual after := by
  apply associated.send_complete_of_cancellation_subtype reflexive transitive functional moved distinct balanced fifo afterPrunes
  intro _ _ _ continuation projected typed sends atNext
  obtain ⟨height, bounded⟩ := choose projected typed sends
  have prunable : ∃ tree, Prunes .send observe continuation tree := by
    cases found : after message.sender with
    | none => simp [TypingContext.endpoint, found] at atNext
    | some entry =>
      have equal : entry.2 = continuation := by simpa [TypingContext.endpoint, found] using atNext
      exact equal ▸ afterPrunes found
  obtain ⟨candidate, cut, valid, typed⟩ := Local.Async.cancellation_of_bounded_matches
    (projected.distinct_labels (ListRelated.refl reflexive) distinct balanced) prunable bounded
  exact ⟨candidate, _, cut.unbounded, valid, typed⟩

end Mpst.Scoped.Async.Association
