import Mpst.Scoped.AsyncAssociationRetainedProjections
import Mpst.Scoped.AsyncAssociationSendContext
import Mpst.Scoped.ControlRuntime

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative Head)
open Local.Async (SendContextWith Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "T" => Tree (Fin n) Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "Act" => Local.Async.Action (Fin n) Label SortName

private def appendSend (message : Communication (Fin n) Label SortName) (queue : Q) : Q :=
  queue ++ [(message.receiver, (message.label, message.payloads))]

private def branchHistory (history : List Act) (direction : Direction) (peer : Fin n) (alt : Alt) : List Act :=
  history ++ [⟨direction, peer, alt.label, alt.sorts⟩]

/-- An earlier visible choice has a cancellation witness at each retained
branch and a rejection witness at each discarded branch. -/
abbrev RetainedSendCancellations (subsort : SortName → SortName → Prop)
    (message : Communication (Fin n) Label SortName) (canReject : List Act → T → Prop)
    (direction : Direction) (peer : Fin n) (history : List Act)
    (queue : Q) (menu : List Alt) (after : B) (canDiscard : Bool) : Prop :=
  RetainedMenu message.sender (appendSend message queue) menu after canDiscard
    (fun original updated => SendContextWith subsort Tree.observes message.receiver message.label message.payloads
      canReject (branchHistory history direction peer original) original.next updated)
    (fun original => canReject (branchHistory history direction peer original) original.next)

private def continuationFor (pairs : List (Alt × T)) (alt : Alt) : T :=
  ((pairs.map fun pair => (pair.1.label, pair.2)).lookup alt.label).getD alt.next

private theorem continuationFor_eq {pairs : List (Alt × T)} {pair : Alt × T}
    (distinct : (pairs.map fun kept => kept.1.label).Nodup) (present : pair ∈ pairs) :
    continuationFor pairs pair.1 = pair.2 := by
  induction pairs with
  | nil => cases present
  | cons first rest ih =>
    have unique := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp present with rfl | inTail
    · simp [continuationFor]
    · have away : pair.1.label ≠ first.1.label := by
        intro same
        apply unique.1
        change first.1.label ∈ _
        rw [← same]
        exact List.mem_map_of_mem inTail
      have different : (pair.1.label == first.1.label) = false := Bool.eq_false_iff.mpr (fun same => away (beq_iff_eq.mp same))
      simpa [continuationFor, List.lookup_cons, different] using ih unique.2 inTail

private theorem new_menu {pairs : List (Alt × T)} (distinct : (pairs.map fun pair => pair.1.label).Nodup) :
    pairs.map updateAlternative = (pairs.map Prod.fst).map (fun alt => alt.map (fun _ => continuationFor pairs alt)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro pair present
  simp [updateAlternative, continuationFor_eq distinct present]

/-- Rebuild a visible choice and the sender's cancellation witness.
The local input menu keeps its original order even if it was projected
in a different order from the global menu. -/
theorem RetainedSendCancellations.visible {message : Communication (Fin n) Label SortName}
    {canReject : List Act → T → Prop} {direction : Direction} {peer : Fin n} {history : List Act}
    {queue : Q} {localFirst : Alt} {localRest menu : List Alt} {endpoint : T} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B} {canDiscard : Bool}
    (retained : RetainedSendCancellations subsort message canReject direction peer history queue menu
      (.cons label sorts first rest) canDiscard)
    (visible : VisibleTo message.sender (.ready channel) direction peer)
    (seen : Tree.observes endpoint (.choice direction peer localFirst localRest))
    (order : (localFirst :: localRest).Perm menu)
    (distinct : ((localFirst :: localRest).map Alternative.label).Nodup)
    (keepInputs : direction = .receive → canDiscard = false)
    (differentOutputs : direction = .send → message.receiver ≠ peer) :
    ∃ updated, Projects Tree.observes message.sender (.branch (.ready channel) label sorts first rest)
        (appendSend message queue) updated ∧
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject history endpoint updated := by
  obtain ⟨pairs, subset, keeps, paired, compared, rejected⟩ := retained
  have keptDistinct : (pairs.map fun pair => pair.1.label).Nodup := by
    rw [← Function.comp_def, ← List.map_map]
    exact (subset.map Alternative.label).nodup ((order.map Alternative.label).nodup_iff.mp distinct)
  let next := continuationFor pairs
  let remap (alt : Alt) := alt.map (fun _ => next alt)
  have cancelled {alt : Alt} (present : alt ∈ pairs.map Prod.fst) :
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject
        (branchHistory history direction peer alt) alt.next (next alt) := by
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp present
    change SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject
      (branchHistory history direction peer pair.1) pair.1.next (continuationFor pairs pair.1)
    rw [continuationFor_eq keptDistinct member]
    exact compared pair member
  have projectedMenu : MenuMatches (fun state type => Projects Tree.observes message.sender state (appendSend message queue) type)
      ((pairs.map Prod.fst).map remap) (.cons label sorts first rest) :=
    new_menu keptDistinct ▸ paired
  cases direction with
  | receive =>
    have allKept := keeps (keepInputs rfl)
    let head := Head.choice .receive peer (remap localFirst) (localRest.map remap)
    have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
    refine ⟨Tree.graft head, Projects.of_visible_ready visible shown ((show (localFirst :: localRest).Perm (pairs.map Prod.fst) from allKept.symm ▸ order).map remap) projectedMenu,
      .earlierInput next seen shown ?_⟩
    intro alt member
    exact cancelled (allKept.symm ▸ order.mem_iff.mp member)
  | send =>
    cases pairs with
    | nil => cases projectedMenu
    | cons firstPair more =>
      let head := Head.choice .send peer (remap firstPair.1) ((more.map Prod.fst).map remap)
      have shown : Tree.observes (Tree.graft head) head := Tree.head_graft _
      refine ⟨Tree.graft head, Projects.of_visible_ready visible shown (.refl _) projectedMenu,
        .earlierOutput next (differentOutputs rfl) seen shown ?_ ?_ ?_⟩
      · intro alt member
        exact order.mem_iff.mpr (subset.subset member)
      · intro alt member
        exact cancelled member
      · intro alt old absent
        exact rejected alt (order.mem_iff.mp old) absent

/-- Advance exactly the chosen alternatives in global order, recording
cancellation evidence for the retained ones and the supplied justification
for each removal. A nonempty chosen menu remains nonempty. -/
theorem RetainedSendCancellations.advance {message : Communication (Fin n) Label SortName}
    {canReject : List Act → T → Prop} {direction : Direction} {peer : Fin n} {history : List Act}
    {queue : Q} {menu : List Alt} {before : B} {canDiscard : Bool} (keep : Alt → Prop)
    (paired : MenuMatches (fun next type => Projects Tree.observes message.sender next queue type) menu before)
    (keepAll : canDiscard = false → ∀ alt ∈ menu, keep alt)
    (advanceChild : ∀ alt ∈ menu, keep alt → ∀ {child index}, At alt.label alt.sorts child index before →
      Projects Tree.observes message.sender child queue alt.next →
      ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
        Projects Tree.observes message.sender residual (appendSend message queue) updated ∧
        SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject
          (branchHistory history direction peer alt) alt.next updated)
    (rejectChild : ∀ alt ∈ menu, ¬ keep alt → canReject (branchHistory history direction peer alt) alt.next) :
    ∃ after, StepMenuWith (PayloadSubsort subsort) ⟨.send, message⟩ canDiscard before after ∧
      RetainedSendCancellations subsort message canReject direction peer history queue menu after canDiscard ∧
      ((∃ alt ∈ menu, keep alt) → after ≠ .nil) := by
  classical
  induction paired with
  | nil => exact ⟨.nil, .nil, RetainedMenu.nil, by simp⟩
  | @cons child target tail rest label sorts projected _ ih =>
    let first : Alt := ⟨label, sorts, target⟩
    obtain ⟨after, moved, retained, someKept⟩ := ih
      (fun all alt present => keepAll all alt (List.mem_cons_of_mem _ present))
      (fun alt present chosen {_ _} selected => advanceChild alt (List.mem_cons_of_mem _ present) chosen (.there selected))
      (fun alt present => rejectChild alt (List.mem_cons_of_mem _ present))
    by_cases chosen : keep first
    · obtain ⟨residual, updated, step, projects, cut⟩ := advanceChild first List.mem_cons_self chosen .here projected
      exact ⟨.cons label sorts residual after, .keep step moved, RetainedMenu.keep projects cut retained, by simp⟩
    · have canDrop : canDiscard = true := Bool.eq_true_of_ne_false fun all => chosen (keepAll all first List.mem_cons_self)
      subst canDiscard
      refine ⟨after, .discard moved, RetainedMenu.discard (rejectChild first List.mem_cons_self chosen) retained, ?_⟩
      rintro ⟨alt, present, kept⟩
      rcases List.mem_cons.mp present with rfl | inTail
      · exact (chosen kept).elim
      · exact someKept ⟨alt, inTail, kept⟩

/-- A visible earlier ready choice can be crossed when its retained
branches all supply the selected send. The proof builds one global step
and a projection whose cancellation witness respects the same choices. -/
theorem Projects.send_through_visible_ready {message : Communication (Fin n) Label SortName}
    {canReject : List Act → T → Prop} {direction : Direction} {peer : Fin n} {history : List Act}
    {queue : Q} {localFirst : Alt} {localRest menu : List Alt} {endpoint : T} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    (visible : VisibleTo message.sender (.ready channel) direction peer)
    (seen : Tree.observes endpoint (.choice direction peer localFirst localRest))
    (order : (localFirst :: localRest).Perm menu)
    (paired : MenuMatches (fun next type => Projects Tree.observes message.sender next queue type) menu (.cons label sorts first rest))
    (distinct : ((localFirst :: localRest).map Alternative.label).Nodup)
    (differentOutputs : direction = .send → message.receiver ≠ peer)
    (keep : Alt → Prop) (someKept : ∃ alt ∈ menu, keep alt)
    (keepInputs : direction = .receive → ∀ alt ∈ menu, keep alt)
    (advanceChild : ∀ alt ∈ menu, keep alt →
      ∀ {child index}, At alt.label alt.sorts child index (.cons label sorts first rest) →
      Projects Tree.observes message.sender child queue alt.next →
      ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
        Projects Tree.observes message.sender residual (appendSend message queue) updated ∧
        SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject
          (branchHistory history direction peer alt) alt.next updated)
    (rejectChild : ∀ alt ∈ menu, ¬ keep alt → canReject (branchHistory history direction peer alt) alt.next) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest) residual ∧
      Projects Tree.observes message.sender residual (appendSend message queue) updated ∧
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject history endpoint updated := by
  let canDiscard := decide (direction = .send)
  have keepsInput : direction = .receive → canDiscard = false := by
    intro receives
    simp [canDiscard, receives]
  have keepAll : canDiscard = false → ∀ alt ∈ menu, keep alt := by
    intro all
    cases direction with
    | receive => exact keepInputs rfl
    | send => simp [canDiscard] at all
  obtain ⟨newMenu, advanced, retained, nonempty⟩ := RetainedSendCancellations.advance (canDiscard := canDiscard)
    keep paired keepAll advanceChild rejectChild
  cases newMenu with
  | nil => exact (nonempty someKept rfl).elim
  | cons newLabel newSorts next newRest =>
    obtain ⟨updated, projected, cut⟩ := retained.visible visible seen order distinct keepsInput differentOutputs
    refine ⟨_, updated, ?_, projected, cut⟩
    cases visible with
    | readySend sender => exact .anticipateSend sender (differentOutputs rfl) advanced
    | readyReceive receiver =>
      have notSender : message.sender ≠ channel.sender := fun same => channel.distinct (same.symm.trans receiver)
      change StepMenuWith (PayloadSubsort subsort) (Event.mk .send message) false _ _ at advanced
      cases advanced with
      | keep first rest => exact .underReady notSender (.keep first rest)

end Mpst.Scoped.Async.Association
