import Mpst.Process.Async.Preciseness.FiniteBranching

namespace Mpst.Process.Async

open Scoped (Global)
open Scoped.Local.Async (AsyncSubtype)

variable {n : Nat} {Label SortName : Type} {Value : SortName → Type}

local notation "L" => Scoped.Async.Endpoint n Label SortName
local notation "LocalAct" => Global.LocalAction (Fin n) Label SortName

private theorem valid_linear [DecidableEq Label] {hole : Fin n} {tested : List LocalAct}
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1) :
    let expected := Global.linearEndpoint tested
    expected.recursionFree ∧ expected.distinctLabels ∧ Global.peersDistinct hole expected := by
  induction tested with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons action rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := action
    obtain ⟨finite, unique, peers⟩ := ih (fun action member => distinct action (List.mem_cons_of_mem _ member))
    refine ⟨?_, ?_, distinct _ List.mem_cons_self, peers, trivial⟩
    · simpa only [Global.linearEndpoint, Scoped.Term.recursionFree, Scoped.Branches.recursionFree,
        Bool.and_true] using finite
    · simpa [Global.linearEndpoint, Scoped.Term.distinctLabels, Scoped.Branches.distinctAlternatives,
        Scoped.Branches.labels] using unique

/-- Asynchronous subtyping is exactly fair-liveness replacement against a
finite linear expected endpoint. Its actions may include sends and receives.
The candidate may branch, recurse, and use both directions. -/
theorem preciseness_of_finite_linear_expected [DecidableEq Label]
    (value : ∀ sort, Value sort) {hole : Fin n} {candidate : L} {tested : List LocalAct}
    (candidateValid : candidate.guarded ∧ candidate.distinctLabels ∧ Global.peersDistinct hole candidate)
    (distinct : ∀ action ∈ tested, hole ≠ action.2.1) :
    let expected := Global.linearEndpoint tested
    AsyncSubtype candidate expected ↔
      ∀ (context : Sync.Context n Label Value), context.hole = hole →
        ∀ queues, LiveReplacementAt context queues candidate expected := by
  obtain ⟨finite, unique, peers⟩ := valid_linear distinct
  exact preciseness_of_recursion_free_expected value candidateValid
    ⟨Scoped.Term.recursionFree_guarded finite, unique, peers⟩ finite

end Mpst.Process.Async
