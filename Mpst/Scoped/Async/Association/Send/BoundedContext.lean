import Mpst.Scoped.Async.Association.Send.Context

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (PayloadSubsort)

variable {Role Label SortName B : Type}

local notation "Act" => Action Role Label SortName
local notation "Alt" => Alternative Label SortName B

variable (subsort : SortName → SortName → Prop)
variable (right : Observe Role Label SortName B)
variable (peer : Role) (label : Label) (sorts : List SortName)

/-- Give a cancellation witness a uniform bound on the number of visible
choices on any retained branch, including the send being cancelled. -/
inductive SendContextWithin (canDiscard : List Act → B → Prop) : Nat → List Act → B → B → Prop where
  | send {first picked : Alt} {rest : List Alt} :
      right before (.choice .send peer first rest) →
      ((first :: rest).map Alternative.label).Nodup →
      picked ∈ first :: rest → picked.label = label →
      PayloadSubsort subsort sorts picked.sorts →
      SendContextWithin canDiscard (bound + 1) history before picked.next
  | earlierInput {other : Role} {first : Alt} {rest : List Alt} (next : Alt → B) :
      right before (.choice .receive other first rest) →
      right after (.choice .receive other (first.map (fun _ => next first))
        (rest.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ first :: rest,
        SendContextWithin canDiscard bound (history ++ [⟨.receive, other, alt.label, alt.sorts⟩]) alt.next (next alt)) →
      SendContextWithin canDiscard (bound + 1) history before after
  | earlierOutput {other : Role} {first kept : Alt} {rest remaining : List Alt} (next : Alt → B) :
      peer ≠ other → right before (.choice .send other first rest) →
      right after (.choice .send other (kept.map (fun _ => next kept))
        (remaining.map fun alt => alt.map (fun _ => next alt))) →
      (∀ alt ∈ kept :: remaining, alt ∈ first :: rest) →
      (∀ alt ∈ kept :: remaining,
        SendContextWithin canDiscard bound (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) alt.next (next alt)) →
      (∀ alt ∈ first :: rest, alt ∉ kept :: remaining →
        canDiscard (history ++ [⟨.send, other, alt.label, alt.sorts⟩]) alt.next) →
      SendContextWithin canDiscard (bound + 1) history before after

variable {subsort right peer label sorts}

theorem SendContextWithin.unbounded {canDiscard : List Act → B → Prop} {bound : Nat}
    {history : List Act} {before after : B}
    (context : SendContextWithin subsort right peer label sorts canDiscard bound history before after) :
    SendContextWith subsort right peer label sorts canDiscard history before after := by
  induction context with
  | send seen labels offered tagged payload => exact .send seen labels offered tagged payload
  | earlierInput next seen updated _ ih => exact .earlierInput next seen updated ih
  | earlierOutput next different seen updated subset _ rejected ih =>
    exact .earlierOutput next different seen updated subset ih rejected

theorem SendContextWithin.raise {canDiscard : List Act → B → Prop} {bound upper : Nat}
    {history : List Act} {before after : B}
    (context : SendContextWithin subsort right peer label sorts canDiscard bound history before after)
    (le : bound ≤ upper) : SendContextWithin subsort right peer label sorts canDiscard upper history before after := by
  induction context generalizing upper with
  | send seen labels offered tagged payload =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ => exact .send seen labels offered tagged payload
  | earlierInput next seen updated _ ih =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ => exact .earlierInput next seen updated (fun alt present => ih alt present (Nat.le_of_succ_le_succ le))
  | earlierOutput next different seen updated subset _ rejected ih =>
    cases upper with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ =>
      exact .earlierOutput next different seen updated subset
        (fun alt present => ih alt present (Nat.le_of_succ_le_succ le)) rejected

private theorem bounded_menu {canDiscard : List Act → B → Prop} (alts : List Alt)
    {next : Alt → B} {history : Alt → List Act}
    (children : ∀ alt ∈ alts, ∃ bound,
      SendContextWithin subsort right peer label sorts canDiscard bound (history alt) alt.next (next alt)) :
    ∃ bound, ∀ alt ∈ alts,
      SendContextWithin subsort right peer label sorts canDiscard bound (history alt) alt.next (next alt) := by
  induction alts with
  | nil => exact ⟨0, by simp⟩
  | cons first rest ih =>
    obtain ⟨headBound, head⟩ := children first List.mem_cons_self
    obtain ⟨restBound, tail⟩ := ih (fun alt present => children alt (List.mem_cons_of_mem _ present))
    refine ⟨max headBound restBound, ?_⟩
    intro alt present
    rcases List.mem_cons.mp present with rfl | inside
    · exact head.raise (Nat.le_max_left _ _)
    · exact (tail alt inside).raise (Nat.le_max_right _ _)

/-- The retained menus are finite, so all branches of a cancellation
witness share one height bound. -/
theorem SendContextWith.exists_bound {canDiscard : List Act → B → Prop} {history : List Act} {before after : B}
    (context : SendContextWith subsort right peer label sorts canDiscard history before after) :
    ∃ bound, SendContextWithin subsort right peer label sorts canDiscard bound history before after := by
  induction context with
  | send seen labels offered tagged payload => exact ⟨1, .send seen labels offered tagged payload⟩
  | earlierInput next seen updated _ ih =>
    obtain ⟨bound, children⟩ := bounded_menu _ ih
    exact ⟨bound + 1, .earlierInput next seen updated children⟩
  | earlierOutput next different seen updated subset _ rejected ih =>
    obtain ⟨bound, children⟩ := bounded_menu _ ih
    exact ⟨bound + 1, .earlierOutput next different seen updated subset children rejected⟩

end Mpst.Scoped.Local.Async
