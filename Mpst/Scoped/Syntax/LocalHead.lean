import Mpst.Scoped.Async.Local
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Scoped

variable {Role Label SortName : Type} {depth : Nat}

namespace Local

local notation "L" => Local Role Label SortName depth

/-- Expose the next local action or termination. -/
abbrev Exposes : L → L → Prop := Term.Exposes

namespace Exposes

export Mpst.Scoped.Term.Exposes («end» branch unfold)

theorem unique {before head other : L} (first : Exposes before head) (second : Exposes before other) :
    head = other := Term.Exposes.unique first second

end Exposes

/-- An action of an already exposed branch. -/
inductive HeadStep (direction : Direction) (peer : Role) (label : Label) (sorts : List SortName) :
    L → L → Prop where
  | select : Branches.Selects label sorts next (.cons first payloads continuation rest) →
      HeadStep direction peer label sorts (.branch (direction, peer) first payloads continuation rest) next

theorem HeadStep.choice_of_branch {direction branchDirection : Direction} {peer branchPeer : Role}
    {label firstLabel : Label} {sorts firstSorts : List SortName}
    {first next : L} {rest : Branches (Direction × Role) Label SortName depth}
    (move : HeadStep direction peer label sorts (.branch (branchDirection, branchPeer) firstLabel firstSorts first rest)
      next) :
    direction = branchDirection ∧ peer = branchPeer ∧
      Branches.Selects label sorts next (.cons firstLabel firstSorts first rest) := by
  cases move with
  | select selected => exact ⟨rfl, rfl, selected⟩

theorem HeadStep.step {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {head after : L} (step : HeadStep direction peer label sorts head after) :
    Step direction peer label sorts head after := by
  cases step with
  | select selected =>
    cases selected with
    | here => exact .selectHead
    | there selected => exact .selectTail selected

theorem Exposes.step {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {before head after : L} (exposed : Exposes before head)
    (action : HeadStep direction peer label sorts head after) :
    Step direction peer label sorts before after := by
  induction exposed with
  | «end» => cases action
  | branch => exact action.step
  | unfold _ ih => exact .unfold (ih action)

theorem Step.exposes {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {before after : L} (action : Step direction peer label sorts before after) :
    ∃ head, Exposes before head ∧ HeadStep direction peer label sorts head after := by
  induction action with
  | selectHead => exact ⟨_, .branch, .select .here⟩
  | selectTail selected => exact ⟨_, .branch, .select (.there selected)⟩
  | unfold _ ih =>
    obtain ⟨head, exposed, headAction⟩ := ih
    exact ⟨head, .unfold exposed, headAction⟩

theorem Exposes.step_iff {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {before head after : L} (exposed : Exposes before head) :
    Step direction peer label sorts before after ↔ HeadStep direction peer label sorts head after := by
  constructor
  · intro action
    obtain ⟨_, other, headAction⟩ := action.exposes
    exact other.unique exposed ▸ headAction
  · exact exposed.step

/-- A local head chooses one peer and direction for its entire menu. -/
theorem Step.direction_peer {before firstAfter secondAfter : Local Role Label SortName depth}
    {firstDir secondDir : Direction} {firstPeer secondPeer : Role}
    {firstLabel secondLabel : Label} {firstSorts secondSorts : List SortName}
    (first : Step firstDir firstPeer firstLabel firstSorts before firstAfter)
    (second : Step secondDir secondPeer secondLabel secondSorts before secondAfter) :
    firstDir = secondDir ∧ firstPeer = secondPeer := by
  obtain ⟨_, firstExposes, firstHead⟩ := first.exposes
  have secondHead := firstExposes.step_iff.mp second
  cases firstHead
  cases secondHead
  exact ⟨rfl, rfl⟩

end Local
end Mpst.Scoped
