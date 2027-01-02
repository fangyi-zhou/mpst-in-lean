import Mpst.Scoped.Async.Association.Projection.Frontier

namespace Mpst.Scoped.Async.Association

open Local (Alternative Observe ObservedStep)
open Local.Async (Action AsyncSubSubsort Follows Path Prunes RefinesSubsort Tree)

variable {n : Nat} {Label SortName A B : Type}

local notation "Act" => Action (Fin n) Label SortName
local notation "Linear" => Path Act

theorem SingletonInputPrefix.follows {observe : Observe (Fin n) Label SortName B}
    (functional : observe.Functional) {inputs : List Act} {start tip : B} {path : Linear}
    (inputsPrefix : SingletonInputPrefix observe inputs start tip) (follows : Follows observe start path) :
    ∃ tail, path = Path.prepend inputs tail ∧ Follows observe tip tail := by
  induction inputsPrefix generalizing path with
  | empty => exact ⟨path, rfl, follows⟩
  | input exposed _ ih =>
    obtain ⟨suffix, rfl, next⟩ := follows.singleton_head functional exposed
    obtain ⟨tail, rfl, atTip⟩ := ih next
    exact ⟨tail, rfl, atTip⟩

private theorem matching_input_in_prefix {inputs skipped : List Act} {matched wanted : Act}
    {referenceTail afterMatch : Linear}
    (receives : wanted.direction = .receive)
    (legal : ∀ prior ∈ skipped, wanted.CanOvertake prior)
    (comparison : wanted.direction = matched.direction)
    (shape : Path.prepend skipped (.cons matched afterMatch) = Path.prepend inputs referenceTail)
    (tip : referenceTail = .end ∨ ∃ send tail, referenceTail = .cons send tail ∧ send.direction = .send) :
    ∃ rest, inputs = skipped ++ matched :: rest := by
  have matchedInput : matched.direction = .receive := comparison.symm.trans receives
  have blocked (same : referenceTail = .cons matched afterMatch) : False := by
    rcases tip with ended | ⟨output, tail, chosen, sends⟩
    · have impossible := congrArg (fun path : Linear => path.atIndex 0) (ended.symm.trans same)
      cases impossible
    · obtain ⟨rfl, _⟩ := Path.cons_injective (chosen.symm.trans same)
      exact Direction.noConfusion (sends.symm.trans matchedInput)
  rcases Path.compare_prepended shape with ⟨extra, displayed, rest⟩ | ⟨extra, displayed, rest⟩
  · cases extra with
    | nil => exact (blocked rest.symm).elim
    | cons first tail =>
      obtain ⟨rfl, _⟩ := Path.cons_injective rest
      exact ⟨tail, displayed⟩
  · cases extra with
    | nil => exact (blocked rest).elim
    | cons first tail =>
      rcases tip with ended | ⟨output, later, chosen, sends⟩
      · have impossible := congrArg (fun path : Linear => path.atIndex 0) (ended.symm.trans rest)
        cases impossible
      · have same := (Path.cons_injective (chosen.symm.trans rest)).1
        have before : first ∈ skipped := by
          rw [displayed]
          exact List.mem_append_right _ List.mem_cons_self
        have canCross : wanted.CanOvertake first := legal first before
        rw [Action.CanOvertake, receives] at canCross
        exact Direction.noConfusion ((same ▸ sends).symm.trans canCross.1)

/-- If a reference endpoint exposes a finite input prefix followed by an
output or termination, its subtype can send or receive. Any initial
receive must match within the prefix, before its first output. -/
theorem SingletonInputPrefix.subtype_initial_action {subsort : SortName → SortName → Prop}
    {observe : Observe (Fin n) Label SortName A} {reference : Observe (Fin n) Label SortName B}
    (functional : reference.Functional) {source : A} {endpoint tip : B} {inputs : List Act}
    (inputsPrefix : SingletonInputPrefix reference inputs endpoint tip)
    (typed : AsyncSubSubsort subsort observe reference source endpoint)
    (prunable : ∃ pruned, Prunes .send observe source pruned)
    {right : Tree (Fin n) Label SortName} (rightPrunes : Prunes .receive reference endpoint right)
    (tipHead : (reference tip .end ∧ inputs ≠ []) ∨
      ∃ peer first rest, reference tip (.choice .send peer first rest)) :
    ∃ (action : Act) (next : A), ObservedStep observe action.direction action.peer action.label action.sorts source next ∧
      (action.direction = .send ∨ ∃ matched skipped rest,
        inputs = skipped ++ matched :: rest ∧ action.Subsort subsort matched ∧
          (∀ prior ∈ skipped, action.CanOvertake prior)) := by
  obtain ⟨left, leftPrunes⟩ := prunable
  obtain ⟨p, q, followsP, followsQ, related⟩ := typed left leftPrunes right rightPrunes
  obtain ⟨qTail, rfl, suffix⟩ := inputsPrefix.follows functional (rightPrunes.source_path followsQ)
  have tailCase : qTail = .end ∨ ∃ send tail, qTail = .cons send tail ∧ send.direction = .send := by
    rcases tipHead with ⟨ended, _⟩ | ⟨peer, first, rest, exposed⟩
    · exact .inl ((Follows.end_head functional ended).mp suffix)
    · obtain ⟨alt, _, remaining, rfl, _⟩ := suffix.choice_head functional exposed
      exact .inr ⟨_, remaining, rfl, rfl⟩
  rcases (Follows.eq_1 _ _ _).mp (leftPrunes.source_path followsP) with
    ⟨empty, _⟩ | ⟨action, next, visible, stepped, _⟩
  · have rightEnd : (Path.prepend inputs qTail).atIndex 0 = none := by
      cases first : (Path.prepend inputs qTail).atIndex 0 with
      | none => rfl
      | some head =>
        obtain ⟨_, _, impossible, _⟩ := (related.sameActions subsort head.direction head.peer).mpr
          ⟨0, head, first, rfl, rfl⟩
        rw [Path.eq_end empty] at impossible
        cases impossible
    cases inputs with
    | cons => cases rightEnd
    | nil =>
      rcases tailCase with ended | ⟨send, tail, rfl, _⟩
      · rcases tipHead with ⟨_, nonempty⟩ | ⟨peer, first, rest, exposed⟩
        · exact (nonempty rfl).elim
        · obtain ⟨_, _, remaining, shape, _⟩ := suffix.choice_head functional exposed
          rw [ended] at shape
          have impossible := congrArg (fun path : Linear => path.atIndex 0) shape
          cases impossible
      · cases rightEnd
  · refine ⟨action, next, stepped, ?_⟩
    cases direction : action.direction with
    | send => exact .inl rfl
    | receive =>
      right
      rw [Path.eq_cons visible] at related
      obtain ⟨matched, skipped, rightRest, shape, compared, legal, _⟩ := related.invert_head subsort
      obtain ⟨rest, inPrefix⟩ := matching_input_in_prefix direction legal compared.1 shape.symm tailCase
      exact ⟨matched, skipped, rest, inPrefix, compared, legal⟩

end Mpst.Scoped.Async.Association
