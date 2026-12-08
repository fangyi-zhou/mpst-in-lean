import Mpst.Scoped.AsyncAssociationReceiveMerge
import Mpst.Scoped.AsyncAssociationReceiveProjection

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative FullMerge Head)
open Local.Async (InputContext ReceiveContext Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {accepts : List SortName → List SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Menu" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "Action" => Event (Fin n) Label SortName

private abbrev ReceiverCut (event : Action) :=
  ReceiveContext (Tree.observes (Label := Label) (SortName := SortName)) event.communication.sender
    event.communication.label event.communication.payloads

private def updated (pair : Alt × T) : Alt := pair.1.map (fun _ => pair.2)

private def ReceivedMenu (event : Action) (queue : Q) (before : List Alt) (after : Menu) : Prop :=
  ∃ pairs : List (Alt × T), pairs.map Prod.fst = before ∧
    MenuMatches (fun next endpoint => Projects Tree.observes event.communication.receiver next queue endpoint)
      (pairs.map updated) after ∧
    ∀ pair ∈ pairs, ReceiverCut event pair.1.next pair.2

omit [DecidableEq Label] in
private theorem menu_labels {related : R → T → Prop} {menu : List Alt} {branches : Menu}
    (paired : MenuMatches related menu branches) : menu.map Alternative.label = branches.labels := by
  induction paired with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Branches.labels, ih]

private theorem distinct_menu {related : R → T → Prop} {menu : List Alt}
    {label : Label} {sorts : List SortName} {first : R} {rest : Menu} {channel : Channel (Fin n)}
    (paired : MenuMatches related menu (.cons label sorts first rest))
    (distinct : (.branch (.ready channel) label sorts first rest : R).distinctLabels) :
    (menu.map Alternative.label).Nodup := by
  rw [menu_labels paired]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp distinct).1).1

omit [DecidableEq Label] in
private theorem same_pair_of_same_first {pairs : List (Alt × T)} {a b : Alt × T}
    (distinct : (pairs.map Prod.fst).Nodup)
    (aIn : a ∈ pairs) (bIn : b ∈ pairs) (same : a.1 = b.1) : a = b := by
  induction pairs with
  | nil => cases aIn
  | cons first rest ih =>
    have ⟨fresh, tailUnique⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp aIn with atFirst | laterA
    · subst a
      rcases List.mem_cons.mp bIn with atFirst | laterB
      · exact atFirst.symm
      · exact (fresh (same.symm ▸ List.mem_map_of_mem laterB)).elim
    · rcases List.mem_cons.mp bIn with atFirst | laterB
      · subst b
        exact (fresh (same ▸ List.mem_map_of_mem laterA)).elim
      · exact ih tailUnique laterA laterB

private theorem ReceivedMenu.mapped {event : Action} {queue : Q} {before : List Alt} {after : Menu}
    (received : ReceivedMenu event queue before after) (distinct : before.Nodup) :
    ∃ update : Alt → T,
      MenuMatches (fun next endpoint => Projects Tree.observes event.communication.receiver next queue endpoint)
        (before.map fun alt => alt.map (fun _ => update alt)) after ∧
      ∀ alt ∈ before, ReceiverCut event alt.next (update alt) := by
  classical
  obtain ⟨pairs, original, projected, cuts⟩ := received
  subst before
  let update (alt : Alt) : T :=
    if existsPair : ∃ pair ∈ pairs, pair.1 = alt then existsPair.choose.2 else alt.next
  have picked (pair : Alt × T) (present : pair ∈ pairs) : update pair.1 = pair.2 := by
    have existsPair : ∃ p ∈ pairs, p.1 = pair.1 := ⟨pair, present, rfl⟩
    simp only [update, dite_eq_left existsPair]
    exact congrArg Prod.snd (same_pair_of_same_first distinct existsPair.choose_spec.1 present existsPair.choose_spec.2)
  refine ⟨update, ?_, ?_⟩
  · have menu : pairs.map updated = (pairs.map Prod.fst).map (fun alt => alt.map (fun _ => update alt)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro pair present
      simp only [updated, Function.comp_apply, Alternative.map, picked pair present]
    exact menu ▸ projected
  · intro alt present
    obtain ⟨pair, belongs, rfl⟩ := List.mem_map.mp present
    rw [picked pair belongs]
    exact cuts pair belongs

private theorem receive_ready_hidden {event : Action} {queue : Q} {menu : List Alt}
    {branchFirst : R} {branchRest : Menu} {label : Label} {sorts : List SortName} {type : T}
    {channel : Channel (Fin n)} {accepted : Label → List SortName → Prop}
    (sender : event.communication.receiver ≠ channel.sender)
    (receiver : event.communication.receiver ≠ channel.receiver)
    (merged : FullMerge Tree.observes (menu.map Alternative.next) type)
    (input : InputContext Tree.observes event.communication.sender accepted type)
    (received : ReceivedMenu event queue menu (.cons label sorts branchFirst branchRest)) :
    ∃ result, Projects Tree.observes event.communication.receiver
      (.branch (.ready channel) label sorts branchFirst branchRest) queue result ∧ ReceiverCut event type result := by
  obtain ⟨pairs, original, projections, cuts⟩ := received
  let continuations := pairs.map fun pair => (pair.1.next, pair.2)
  have origins : continuations.map Prod.fst = menu.map Alternative.next := by
    rw [← original]
    simp only [continuations, List.map_map]
    rfl
  have revised : continuations.map Prod.snd = (pairs.map updated).map Alternative.next := by
    simp only [continuations, List.map_map]
    rfl
  have children : ∀ pair ∈ continuations, ReceiverCut event pair.1 pair.2 := by
    intro pair present
    obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp present
    exact cuts original belongs
  obtain ⟨result, newMerged, removed⟩ := Local.Async.FullMerge.receiveContext input (origins.symm ▸ merged) children
  rw [revised] at newMerged
  refine ⟨result, .of_head ?_ ?_ .branch (.readyHidden sender receiver projections newMerged), removed⟩
  · intro inactive
    generalize pairs.map updated = revisedMenu at projections newMerged
    cases projections with
    | cons first _ =>
      exact newMerged.observes_end_of_member Tree.observes_functional
        (List.mem_map_of_mem List.mem_cons_self) (first.heads.1 (hasActingParticipant_ready_first inactive))
  · exact Projects.ready_empty_of_menu projections

private theorem receive_ready_active {event : Action} {queue : Q} {menu : List Alt}
    {branchFirst : R} {branchRest : Menu} {label : Label} {sorts : List SortName}
    {type : T} {first : Alt} {rest : List Alt}
    {channel : Channel (Fin n)} (receiver : event.communication.receiver = channel.receiver)
    (different : event.communication.sender ≠ channel.sender)
    (visible : Tree.observes type (.choice .receive channel.sender first rest))
    (order : (first :: rest).Perm menu)
    (distinct : (menu.map Alternative.label).Nodup)
    (received : ReceivedMenu event queue menu (.cons label sorts branchFirst branchRest)) :
    ∃ result, Projects Tree.observes event.communication.receiver
      (.branch (.ready channel) label sorts branchFirst branchRest) queue result ∧ ReceiverCut event type result := by
  have unique : menu.Nodup := (List.pairwise_map.mp distinct).imp (fun different same =>
    different (congrArg Alternative.label same))
  obtain ⟨update, projected, cuts⟩ := received.mapped unique
  let alternatives (alt : Alt) := alt.map (fun _ => update alt)
  let head := Head.choice (Role := Fin n) .receive channel.sender (alternatives first) (rest.map alternatives)
  let result := Tree.graft head
  refine ⟨result, .of_head ?_ ?_ .branch
    (.readyActive (.readyReceive receiver) (Tree.head_graft _) (order.map alternatives) projected), ?_⟩
  · intro inactive
    have active := hasActingParticipant_of_participates
      (Participates.ready (label := label) (sorts := sorts) (first := branchFirst) (rest := branchRest) (.inr receiver))
    cases inactive.symm.trans active
  · exact Projects.ready_empty_of_menu projected
  exact .earlier update different visible (Tree.head_graft _)
    (fun alt member => cuts alt (order.mem_iff.mp member))

omit [DecidableEq Label] in
private theorem channel_of_ends {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    (sender : message.sender = channel.sender) (receiver : message.receiver = channel.receiver) :
    Global.channel message = channel := by
  cases message
  cases channel
  simp_all [Global.channel]

omit [DecidableEq Label] in
private theorem receive_pending_projection {event : Action} {channel : Channel (Fin n)} {label : Label}
    {sorts : List SortName} {before : R} {rest : List (Label × List SortName)}
    (receiving : event.direction = .receive) (permits : PermitsUnderPending event channel)
    (projected : ChannelProjection event.toCfsm.channel
      (.branch (.pending channel 0) label sorts before .nil) (event.toCfsm.message :: rest)) :
    ChannelProjection event.toCfsm.channel before (event.toCfsm.message :: rest) := by
  have distinct : event.toCfsm.channel ≠ fifoChannel channel := by
    intro same
    exact (permits.resolve_left (by simp [receiving])) (fifoChannel_eq_iff.mp same)
  generalize same : event.toCfsm.message :: rest = contents at projected
  cases projected with
  | pending selected child =>
    cases selected
    simpa only [prependMessage, ite_eq_right distinct] using child

/-- A matched global receive preserves the receiver's projected queue and
takes exactly the corresponding receive out of its projected endpoint. -/
theorem Projects.receive_receiver {event : Action} {before after : R} {queue : Q} {type : T}
    {accepted : Label → List SortName → Prop} {messages : List (Label × List SortName)}
    (fifo : ChannelProjection event.toCfsm.channel before (event.toCfsm.message :: messages))
    (projected : Projects Tree.observes event.communication.receiver before queue type)
    (input : InputContext Tree.observes event.communication.sender accepted type)
    (moved : StepWith accepts event before after) (receiving : event.direction = .receive)
    (distinct : before.distinctLabels) :
    ∃ result, Projects Tree.observes event.communication.receiver after queue result ∧ ReceiverCut event type result := by
  revert queue type messages
  refine StepWith.rec
    (motive_1 := fun event before after _ => event.direction = .receive →
      before.distinctLabels → ∀ {queue type messages},
        ChannelProjection event.toCfsm.channel before (event.toCfsm.message :: messages) →
        Projects Tree.observes event.communication.receiver before queue type →
        InputContext Tree.observes event.communication.sender accepted type →
        ∃ result, Projects Tree.observes event.communication.receiver after queue result ∧ ReceiverCut event type result)
    (motive_2 := fun event discard before after _ => event.direction = .receive → discard = false →
      before.distinctAlternatives → ∀ {queue menu messages},
        AlternativesProjection event.toCfsm.channel before (event.toCfsm.message :: messages) →
        MenuMatches (fun next endpoint => Projects Tree.observes event.communication.receiver next queue endpoint)
          menu before →
        (∀ alt ∈ menu, InputContext Tree.observes event.communication.sender accepted alt.next) →
        ReceivedMenu event queue menu after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved receiving distinct
  · intro _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro next message _ _ queue type _ _ projected _
    obtain ⟨_, _, _, exposed, head⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases head with
    | pendingReceiver _ visible continues =>
      exact ⟨_, continues, .consume ⟨_, visible, .choose List.mem_cons_self⟩⟩
    | pendingSender sender _ _ => exact (message.distinct sender.symm).elim
    | pendingHidden _ receiver _ => exact (receiver rfl).elim
  · intro _ _ _ _ _ _ _ _ _ _ fifo _ _
    cases fifo
  · intro label sorts first rest nextFirst nextRest event channel permitted steps ih
      receives valid queue type messages fifo projected input
    obtain ⟨_, _, _, exposed, head⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    have children : AlternativesProjection event.toCfsm.channel (.cons label sorts first rest)
        (event.toCfsm.message :: messages) := by
      cases fifo with
      | ready _ first rest => exact .cons first rest
    have validBranches : (Branches.cons label sorts first rest).distinctAlternatives := by
      simp only [Term.distinctLabels, Bool.and_eq_true] at valid
      exact Bool.and_eq_true_iff.mpr ⟨valid.1.2, valid.2⟩
    cases head with
    | readyActive participates visible order paired =>
      cases participates with
      | readySend sender =>
        rw [Event.subject, receives] at permitted
        exact (permitted sender).elim
      | readyReceive receiver =>
        have different : event.communication.sender ≠ channel.sender := by
          intro sender
          have same := channel_of_ends sender receiver
          cases fifo with
          | ready empty _ _ => cases empty (congrArg fifoChannel same)
        exact receive_ready_active receiver different visible order (distinct_menu paired valid)
          (ih receives rfl validBranches children paired (fun alt present =>
            input.descend Tree.observes _ _ Tree.observes_functional different.symm visible (order.mem_iff.mpr present)))
    | readyHidden sender receiver paired merged =>
      exact receive_ready_hidden sender receiver merged input
        (ih receives rfl validBranches children paired (fun alt present =>
          input.of_halfSupertype Tree.observes _ _ Tree.observes_functional (merged.lower (List.mem_map_of_mem present))))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro first nextFirst label sorts event channel permitted steps ih receives distinct queue type messages fifo projected input
    obtain ⟨_, _, _, exposed, head⟩ := projected.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    have childDistinct : first.distinctLabels := by
      simp only [Term.distinctLabels, Bool.and_eq_true] at distinct
      exact distinct.1.2
    have childFifo := receive_pending_projection receives permitted fifo
    cases head with
    | pendingSender sender queued child =>
      obtain ⟨result, projected, cut⟩ := ih receives childDistinct childFifo child input
      refine ⟨result, .of_head ?_ ?_ .branch (.pendingSender sender queued projected), cut⟩
      · intro inactive
        rw [hasActingParticipant_pending] at inactive
        exact projected.heads.1 (Bool.or_eq_false_iff.mp inactive).2
      · intro empty
        simp [hasQueuedSender_pending, sender] at empty
    | pendingHidden sender receiver child =>
      obtain ⟨result, projected, cut⟩ := ih receives childDistinct childFifo child input
      refine ⟨result, .of_head ?_ ?_ .branch (.pendingHidden sender receiver projected), cut⟩
      · intro inactive
        rw [hasActingParticipant_pending] at inactive
        exact projected.heads.1 (Bool.or_eq_false_iff.mp inactive).2
      · intro empty
        rw [hasQueuedSender_pending] at empty
        exact projected.heads.2.1 (Bool.or_eq_false_iff.mp empty).2
    | pendingReceiver receiver visible child =>
      have different : event.communication.sender ≠ channel.sender := by
        intro sender
        exact (permitted.resolve_left (by simp [receives])) (channel_of_ends sender receiver)
      have context := input.descend Tree.observes _ _ Tree.observes_functional different.symm visible List.mem_cons_self
      obtain ⟨next, projected, cut⟩ := ih receives childDistinct childFifo child context
      let head := Head.choice .receive channel.sender ⟨label, sorts, next⟩ []
      let result := Tree.graft head
      refine ⟨result, .of_head ?_ ?_ .branch (.pendingReceiver receiver (Tree.head_graft _) projected), ?_⟩
      · intro inactive
        simp [hasActingParticipant_pending, receiver] at inactive
      · intro empty
        rw [hasQueuedSender_pending] at empty
        exact projected.heads.2.1 (Bool.or_eq_false_iff.mp empty).2
      · apply ReceiveContext.earlier (fun _ => next) different visible (Tree.head_graft _)
        intro branch present
        obtain rfl := List.mem_singleton.mp present
        exact cut
  · intro _ _ _ _ _ _ _ _ _ paired _
    cases paired
    exact ⟨[], rfl, .nil, by simp⟩
  · intro event before after _ rest nextRest label sorts _ _ firstIH restIH receives keeps distinct _ menu _ channels paired inputs
    obtain ⟨firstDistinct, restDistinct⟩ := Bool.and_eq_true_iff.mp distinct
    cases channels with
    | cons firstFifo restFifo =>
      cases paired with
      | cons firstProjects restProjects =>
        rename_i target offered
        obtain ⟨next, projected, cut⟩ := firstIH receives firstDistinct firstFifo firstProjects (inputs _ List.mem_cons_self)
        obtain ⟨pairs, prior, projects, cuts⟩ := restIH receives keeps restDistinct restFifo restProjects
          (fun alt member => inputs alt (List.mem_cons_of_mem _ member))
        refine ⟨(⟨label, sorts, target⟩, next) :: pairs, by simp only [List.map_cons, prior], .cons projected projects, ?_⟩
        intro pair member
        rcases List.mem_cons.mp member with rfl | later
        · exact cut
        · exact cuts pair later
  · intro _ _ _ _ _ _ _ _ _ impossible
    cases impossible

end Mpst.Scoped.Async.Association
