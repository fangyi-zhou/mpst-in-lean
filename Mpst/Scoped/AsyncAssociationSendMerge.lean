import Mpst.Scoped.AsyncAssociationBoundedSendContext
import Mpst.Scoped.AsyncAssociationSendChoice

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop} {peer : Role} {label : Label} {sorts : List SortName}

local notation "T" => Tree Role Label SortName
local notation "Alt" => Alternative Label SortName T
local notation "Act" => Action Role Label SortName
local notation "Below" => HalfSub Tree.observes Tree.observes
local notation "Cut" => SendContextWithin subsort Tree.observes peer label sorts

private def afterBranch (history : List Act) (direction : Direction) (other : Role) (alt : Alt) : List Act :=
  history ++ [⟨direction, other, alt.label, alt.sorts⟩]

private theorem restrict_menu {height : Nat} {reference operand : List Alt} {next : Alt → T}
    {history : List Act} {direction : Direction} {other : Role}
    (back : Includes (fun b a => Below a b) operand reference)
    (valid : ∀ alt ∈ operand, alt.next.DistinctLabels)
    (restrictChild : ∀ alt ∈ reference, ∀ {child}, Below alt.next child → child.DistinctLabels →
      ∃ updated, Cut (fun _ _ => True) height (afterBranch history direction other alt) child updated ∧
        Below (next alt) updated ∧ updated.DistinctLabels) :
    ∃ update : Alt → T,
      (∀ alt ∈ operand, Cut (fun _ _ => True) height (afterBranch history direction other alt) alt.next (update alt) ∧
        (update alt).DistinctLabels) ∧
      Includes (fun b a => Below a b) (operand.map fun alt => alt.map (fun _ => update alt))
        (reference.map fun alt => alt.map (fun _ => next alt)) := by
  classical
  have candidates : ∀ alt ∈ operand, ∃ updated,
      Cut (fun _ _ => True) height (afterBranch history direction other alt) alt.next updated ∧
      updated.DistinctLabels ∧ ∃ original ∈ reference,
        alt.label = original.label ∧ alt.sorts = original.sorts ∧ Below (next original) updated := by
    intro alt present
    obtain ⟨original, found, tagged, payloads, related⟩ := back alt present
    obtain ⟨updated, cut, compared, deterministic⟩ := restrictChild original found related (valid alt present)
    refine ⟨updated, ?_, deterministic, original, found, tagged, payloads, compared⟩
    simpa only [afterBranch, tagged, payloads] using cut
  let update (alt : Alt) : T := if present : alt ∈ operand then (candidates alt present).choose else alt.next
  have chosen (alt : Alt) (present : alt ∈ operand) :
      Cut (fun _ _ => True) height (afterBranch history direction other alt) alt.next (update alt) ∧
      (update alt).DistinctLabels ∧ ∃ original ∈ reference,
        alt.label = original.label ∧ alt.sorts = original.sorts ∧ Below (next original) (update alt) := by
    simpa only [update, dite_eq_left present] using (candidates alt present).choose_spec
  refine ⟨update, fun alt present => ⟨(chosen alt present).1, (chosen alt present).2.1⟩, ?_⟩
  intro alt present
  obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
  obtain ⟨matched, found, tagged, payloads, compared⟩ := (chosen original offered).2.2
  exact ⟨matched.map (fun _ => next matched), List.mem_map_of_mem found, tagged, payloads, compared⟩

/-- Restrict a cancellation witness for a merged endpoint to one of its
operands. The same output decisions are used at matching histories. The
residual operand stays above the original cancellation's residual under
half subtyping. Rejection evidence is needed at the original endpoint,
where it will be used to prove residual asynchronous subtyping. -/
theorem SendContextWithin.of_halfSupertype {height : Nat} {before after operand : T}
    {history : List Act} {canReject : List Act → T → Prop}
    (cut : Cut canReject height history before after) (below : Below before operand)
    (validSource : before.DistinctLabels) (validAfter : after.DistinctLabels) (validOperand : operand.DistinctLabels) :
    ∃ updated, Cut (fun _ _ => True) height history operand updated ∧ Below after updated ∧ updated.DistinctLabels := by
  induction cut generalizing operand with
  | send seen _ offered tagged payload =>
    obtain ⟨_, _, seenOriginal, seenOperand, halves⟩ := below.heads
    obtain rfl := Tree.observes_functional seenOriginal seen
    cases halves with
    | send forward _ =>
      obtain ⟨other, found, labelEq, sortsEq, related⟩ := forward _ offered
      refine ⟨other.next, .send seenOperand (validOperand.heads seenOperand).1 found
        (labelEq.symm.trans tagged) (sortsEq ▸ payload), related, (validOperand.heads seenOperand).2 other found⟩
  | @earlierInput _ _ _ _ other _ _ next seen seenAfter _ ih =>
    obtain ⟨_, _, seenOriginal, seenOperand, halves⟩ := below.heads
    obtain rfl := Tree.observes_functional seenOriginal seen
    cases halves with
    | @receive operandFirst operandRest _ _ _ back =>
      obtain ⟨update, cuts, related⟩ := restrict_menu (next := next) back (validOperand.heads seenOperand).2
        (fun alt present child compared valid =>
          ih alt present compared ((validSource.heads seen).2 alt present)
            ((validAfter.heads seenAfter).2 (alt.map (fun _ => next alt)) (List.mem_map_of_mem (f := fun original => original.map (fun _ => next original)) present)) valid)
      let head := Head.choice .receive other (operandFirst.map (fun _ => update operandFirst))
        (operandRest.map fun alt => alt.map (fun _ => update alt))
      have updatedSeen : Tree.observes (Tree.graft head) head := Tree.head_graft _
      refine ⟨Tree.graft head, .earlierInput update seenOperand updatedSeen (fun alt member => (cuts alt member).1),
        HalfSub.of_heads seenAfter updatedSeen (.receive related), Tree.DistinctLabels.of_head updatedSeen ?_ ?_⟩
      · simpa [head, Head.alternatives, List.map_map, Alternative.map, Function.comp_def] using (validOperand.heads seenOperand).1
      · intro alt present
        change alt ∈ (operandFirst :: operandRest).map (fun alt => alt.map (fun _ => update alt)) at present
        obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
        exact (cuts original member).2
  | @earlierOutput _ _ _ _ other first kept rest remaining next different seen seenAfter subset _ _ ih =>
    obtain ⟨_, _, seenOriginal, seenOperand, halves⟩ := below.heads
    obtain rfl := Tree.observes_functional seenOriginal seen
    cases halves with
    | @send _ _ specFirst specRest _ forward back =>
      let selected := kept :: remaining
      let options := specFirst :: specRest
      let belongs (alt : Alt) : Bool := decide (alt.label ∈ selected.map Alternative.label)
      let retained := options.filter belongs
      have validHead := validOperand.heads seenOperand
      have retainedLabels : (retained.map Alternative.label).Nodup :=
        ((List.filter_sublist (p := belongs) (l := options)).map Alternative.label).nodup validHead.1
      have operandValid : ∀ alt ∈ retained, alt.next.DistinctLabels :=
        fun alt present => validHead.2 alt (List.mem_filter.mp present).1
      have backKept : Includes (fun b a => Below a b) retained selected := by
        intro alt present
        obtain ⟨available, keptLabel⟩ := List.mem_filter.mp present
        obtain ⟨original, offered, tagged, payloads, compared⟩ := back alt available
        obtain ⟨chosen, keptPresent, sameLabel⟩ := List.mem_map.mp (of_decide_eq_true keptLabel)
        have same := Alternative.eq_of_label (validSource.heads seen).1 offered (subset chosen keptPresent)
          (tagged.symm.trans sameLabel.symm)
        exact ⟨chosen, keptPresent, tagged.trans (congrArg Alternative.label same),
          payloads.trans (congrArg Alternative.sorts same), same ▸ compared⟩
      have forwardLabel : ∀ alt ∈ selected, ∃ matched ∈ retained, alt.label = matched.label := by
        intro alt present
        obtain ⟨matched, available, tagged, _, _⟩ := forward alt (subset alt present)
        refine ⟨matched, List.mem_filter.mpr ⟨available, decide_eq_true ?_⟩, tagged⟩
        exact tagged ▸ List.mem_map_of_mem present
      obtain ⟨update, cuts, related⟩ := restrict_menu (next := next) backKept operandValid
        (fun alt present _ compared valid =>
          ih alt present compared ((validSource.heads seen).2 alt (subset alt present))
            ((validAfter.heads seenAfter).2 (alt.map (fun _ => next alt))
              (List.mem_map_of_mem (f := fun original => original.map (fun _ => next original)) present)) valid)
      let updatedAlt (alt : Alt) := alt.map (fun _ => update alt)
      let afterAlt (alt : Alt) := alt.map (fun _ => next alt)
      have referenceLabels : ((selected.map afterAlt).map Alternative.label).Nodup := by
        exact (validAfter.heads seenAfter).1
      have forwardRelated : Includes Below (selected.map afterAlt) (retained.map updatedAlt) := by
        intro alt present
        obtain ⟨original, offered, rfl⟩ := List.mem_map.mp present
        obtain ⟨matched, available, tagged⟩ := forwardLabel original offered
        have found := List.mem_map_of_mem (f := updatedAlt) available
        obtain ⟨other, otherPresent, sameLabel, payloads, successor⟩ := related (updatedAlt matched) found
        have same := Alternative.eq_of_label referenceLabels otherPresent (List.mem_map_of_mem (f := afterAlt) offered)
          (sameLabel.symm.trans tagged.symm)
        exact ⟨updatedAlt matched, found, tagged, same ▸ payloads.symm, same ▸ successor⟩
      cases keptMenu : retained with
      | nil =>
        obtain ⟨alt, present, _⟩ := forwardLabel kept List.mem_cons_self
        rw [keptMenu] at present
        cases present
      | cons keptFirst keptRest =>
        let head := Head.choice .send other (updatedAlt keptFirst) (keptRest.map updatedAlt)
        have visible : Tree.observes (Tree.graft head) head := Tree.head_graft _
        refine ⟨Tree.graft head, .earlierOutput update different seenOperand visible ?_ ?_ (fun _ _ _ => trivial),
          HalfSub.of_heads seenAfter visible (.send ?_ ?_), Tree.DistinctLabels.of_head visible ?_ ?_⟩
        · intro alt present
          exact (List.mem_filter.mp (keptMenu.symm ▸ present)).1
        · intro alt present
          exact (cuts alt (keptMenu.symm ▸ present)).1
        · simpa only [keptMenu, selected, afterAlt, updatedAlt, List.map_cons] using forwardRelated
        · simpa only [keptMenu, selected, updatedAlt, List.map_cons] using related
        · simpa [head, updatedAlt, Head.alternatives, List.map_map, Alternative.map, Function.comp_def, keptMenu] using retainedLabels
        · intro alt present
          change alt ∈ (keptFirst :: keptRest).map updatedAlt at present
          obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
          exact (cuts original (keptMenu.symm ▸ member)).2

theorem SendContextWith.of_halfSupertype {before after operand : T}
    {history : List Act} {canReject : List Act → T → Prop}
    (cut : SendContextWith subsort Tree.observes peer label sorts canReject history before after) (below : Below before operand)
    (validSource : before.DistinctLabels) (validAfter : after.DistinctLabels) (validOperand : operand.DistinctLabels) :
    ∃ updated, SendContextWith subsort Tree.observes peer label sorts (fun _ _ => True) history operand updated ∧ Below after updated ∧ updated.DistinctLabels := by
  obtain ⟨_, bounded⟩ := cut.exists_bound
  obtain ⟨updated, restricted, compared, valid⟩ := bounded.of_halfSupertype below validSource validAfter validOperand
  exact ⟨updated, restricted.unbounded, compared, valid⟩

end Mpst.Scoped.Local.Async

namespace Mpst.Scoped.Async.Association

open Control (MenuMatches)
open Local (Alternative FullMerge HalfSub)
open Local.Async (SendContextWith SendContextWithin Tree)

variable {n : Nat} {Label SortName : Type} [DecidableEq Label]
variable {subsort : SortName → SortName → Prop}

local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "T" => Tree (Fin n) Label SortName
local notation "Q" => List (Fin n × (Label × List SortName))
local notation "Alt" => Alternative Label SortName T
local notation "Act" => Local.Async.Action (Fin n) Label SortName
local notation "Below" => HalfSub Tree.observes Tree.observes

/-- Lift a sender cancellation through a hidden ready choice. Restrict the
same cancellation to each branch, advance all branches, and merge the new
projections above the cancelled endpoint. -/
theorem Projects.send_through_hidden_ready_within {height : Nat}
    {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    {queue : Q} {before cancelled : T} {menu : List Alt} {history : List Act} {canReject : List Act → T → Prop}
    (sender : message.sender ≠ channel.sender) (receiver : message.sender ≠ channel.receiver)
    (paired : MenuMatches (fun next type => Projects Tree.observes message.sender next queue type)
      menu (.cons label sorts first rest))
    (merged : FullMerge Tree.observes (menu.map Alternative.next) before)
    (cut : SendContextWithin subsort Tree.observes message.receiver message.label message.payloads canReject height history before cancelled)
    (validCut : cancelled.DistinctLabels)
    (advanceChild : ∀ alt ∈ menu, ∀ {child index}, At alt.label alt.sorts child index (.cons label sorts first rest) →
      Projects Tree.observes message.sender child queue alt.next → ∀ {candidate},
      SendContextWithin subsort Tree.observes message.receiver message.label message.payloads (fun _ _ => True)
        height history alt.next candidate → candidate.DistinctLabels →
      ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
        Projects Tree.observes message.sender residual (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
        updated.DistinctLabels ∧ Below candidate updated) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest) residual ∧
      Projects Tree.observes message.sender residual (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      updated.DistinctLabels ∧ Below cancelled updated := by
  obtain ⟨sourceDistinct, operandsDistinct⟩ := merged.distinct_trees
  have advance {alt : Alt} (present : alt ∈ menu) {child index}
      (atChild : At alt.label alt.sorts child index (.cons label sorts first rest))
      (projects : Projects Tree.observes message.sender child queue alt.next) :
      ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
        Projects Tree.observes message.sender residual (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
        updated.DistinctLabels ∧ Below cancelled updated := by
    have member : alt.next ∈ menu.map Alternative.next := List.mem_map_of_mem present
    obtain ⟨candidate, restricted, below, valid⟩ := cut.of_halfSupertype (merged.lower member)
      sourceDistinct validCut (operandsDistinct _ member)
    obtain ⟨residual, updated, moved, projected, updatedValid, compared⟩ :=
      advanceChild alt present atChild projects restricted valid
    exact ⟨residual, updated, moved, projected, updatedValid, below.trans Tree.observes_functional compared⟩
  obtain ⟨newMenu, moved, kept, _⟩ := RetainedMenu.advance (event := Event.mk .send message) (canDiscard := false)
    (compare := fun _ updated => updated.DistinctLabels ∧ Below cancelled updated) (discarded := fun _ => True)
    (fun _ => True) paired (fun _ _ _ => trivial) (fun _ present _ {_ _} picked => advance present picked) (by simp)
  cases moved with
  | keep first rest =>
    have retained : RetainedProjections message.sender (queue ++ [(message.receiver, (message.label, message.payloads))])
        menu (.cons label sorts _ _) false (fun _ => cancelled) := kept
    obtain ⟨updated, projected, compared, distinct⟩ := retained.hidden_from sender receiver (endpoint := cancelled)
      (fun nonempty valid bounds => FullMerge.trees_of_common nonempty validCut valid (fun operand present => by
        obtain ⟨_, _, below⟩ := bounds operand present
        exact below))
    exact ⟨_, updated, .underReady sender (.keep first rest), projected, distinct, compared⟩

theorem Projects.send_through_hidden_ready
    {message : Communication (Fin n) Label SortName} {channel : Channel (Fin n)}
    {label : Label} {sorts : List SortName} {first : R} {rest : B}
    {queue : Q} {before cancelled : T} {menu : List Alt} {history : List Act} {canReject : List Act → T → Prop}
    (sender : message.sender ≠ channel.sender) (receiver : message.sender ≠ channel.receiver)
    (paired : MenuMatches (fun next type => Projects Tree.observes message.sender next queue type)
      menu (.cons label sorts first rest))
    (merged : FullMerge Tree.observes (menu.map Alternative.next) before)
    (cut : SendContextWith subsort Tree.observes message.receiver message.label message.payloads canReject history before cancelled)
    (validCut : cancelled.DistinctLabels)
    (advanceChild : ∀ alt ∈ menu, ∀ {child index}, At alt.label alt.sorts child index (.cons label sorts first rest) →
      Projects Tree.observes message.sender child queue alt.next → ∀ {candidate},
      SendContextWith subsort Tree.observes message.receiver message.label message.payloads (fun _ _ => True)
        history alt.next candidate → candidate.DistinctLabels →
      ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ child residual ∧
        Projects Tree.observes message.sender residual (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
        updated.DistinctLabels ∧ Below candidate updated) :
    ∃ residual updated, SubsortedStep subsort ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest) residual ∧
      Projects Tree.observes message.sender residual (queue ++ [(message.receiver, (message.label, message.payloads))]) updated ∧
      updated.DistinctLabels ∧ Below cancelled updated := by
  obtain ⟨_, bounded⟩ := cut.exists_bound
  exact Projects.send_through_hidden_ready_within sender receiver paired merged bounded validCut
    (fun alt present {_ _} atChild projects {_} restricted valid =>
      advanceChild alt present atChild projects restricted.unbounded valid)

end Mpst.Scoped.Async.Association
