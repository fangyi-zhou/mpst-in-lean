import Mpst.Scoped.AsyncPrunedTrace

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A : Type}
local notation "BranchTree" => Tree Role Label SortName
local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

namespace Pruning.Rule

private theorem back_step {resolve : Direction} {related : A → BranchTree → Prop}
    {original : Head Role Label SortName A} {selected : Head Role Label SortName BranchTree}
    {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName} {after : BranchTree}
    (pruning : Rule resolve related original selected)
    (move : Head.Step direction peer label sorts selected after) :
    ∃ residual, Head.Step direction peer label sorts original residual ∧ related residual after := by
  have mapBack {left : List (Alternative Label SortName A)}
      {right : List (Alternative Label SortName BranchTree)}
      (includes : Includes (fun b a => related a b) right left)
      (member : (⟨label, sorts, after⟩ : Alternative Label SortName BranchTree) ∈ right) :
      ∃ residual, (⟨label, sorts, residual⟩ : Alternative Label SortName A) ∈ left ∧ related residual after := by
    obtain ⟨⟨_, _, residual⟩, present, sameLabel, sameSorts, continues⟩ := includes _ member
    cases sameLabel
    cases sameSorts
    exact ⟨residual, present, continues⟩
  cases pruning with
  | «end» => cases move
  | select includes =>
    cases move with
    | choose member =>
      obtain ⟨residual, present, still⟩ := mapBack includes member
      exact ⟨residual, .choose present, still⟩
  | retain _ originals =>
    cases move with
    | choose member =>
      obtain ⟨residual, present, still⟩ := mapBack originals.backward member
      exact ⟨residual, .choose present, still⟩

end Pruning.Rule

/-- Selecting an output prunes the original type's sends and preserves
all of its receives, so the result is a synchronous subtype. -/
theorem Prunes.send_sync {source : Observe Role Label SortName A} {state : A} {tree : BranchTree}
    (prunes : Prunes .send source state tree) : SyncSub Tree.observes source tree state := by
  let related := fun tree state => Prunes .send source state tree
  apply SyncSub.coinduct Tree.observes source related ?_ tree state prunes
  intro given state chosen
  obtain ⟨head, observed, selection⟩ := Prunes.heads chosen
  refine ⟨given.head, head, rfl, observed, ?_⟩
  generalize given.head = selected at selection ⊢
  cases selection with
  | «end» => exact .end
  | select notice => exact .send notice
  | retain other menu =>
    rename_i direction first rest selected remaining peer
    cases direction with
    | send => exact (other rfl).elim
    | receive => exact .receive menu.forward

/-- Selecting an input makes a synchronous supertype of the original
endpoint, since its received subset suffices for the selected branches. -/
theorem Prunes.receive_sync {source : Observe Role Label SortName A} {state : A} {tree : BranchTree}
    (prunes : Prunes .receive source state tree) : SyncSub source Tree.observes state tree := by
  apply SyncSub.coinduct source Tree.observes (Prunes .receive source) ?_ state tree prunes
  intro state given chosen
  obtain ⟨head, observed, selection⟩ := chosen.heads
  refine ⟨head, given.head, observed, rfl, ?_⟩
  generalize given.head = selected at selection ⊢
  cases selection with
  | «end» => exact .end
  | select notice => exact .receive notice
  | retain other menu =>
    rename_i direction first rest selected remaining peer
    cases direction with
    | send => exact .send menu.forward
    | receive => exact (other rfl).elim

theorem Prunes.back_step {source : Observe Role Label SortName A} {resolve direction : Direction}
    {state : A} {tree after : BranchTree} {peer : Role} {label : Label} {sorts : List SortName}
    (prunes : Prunes resolve source state tree)
    (move : ObservedStep Tree.observes direction peer label sorts tree after) :
    ∃ residual, ObservedStep source direction peer label sorts state residual ∧ Prunes resolve source residual after := by
  obtain ⟨_, observed, selected⟩ := prunes.heads
  obtain ⟨_, root, moves⟩ := move
  obtain ⟨residual, first, continues⟩ := selected.back_step (root.symm ▸ moves)
  exact ⟨residual, ⟨_, observed, first⟩, continues⟩

/-- Every maximal pruned path is an actual maximal path of its source. -/
theorem Prunes.source_path {source : Observe Role Label SortName A} {resolve : Direction}
    {state : A} {tree : BranchTree} {path : Linear}
    (prunes : Prunes resolve source state tree) (follows : Follows Tree.observes tree path) :
    Follows source state path := by
  let related := fun state path => ∃ tree, Prunes resolve source state tree ∧ Follows Tree.observes tree path
  apply Follows.coinduct source related ?_ state path ⟨tree, prunes, follows⟩
  rintro current linear ⟨given, chosen, follows⟩
  have first :
      (linear.atIndex 0 = none ∧ Tree.observes given .end) ∨
        ∃ (action : Act) (next : BranchTree), linear.atIndex 0 = some action ∧
          ObservedStep Tree.observes action.direction action.peer action.label action.sorts given next ∧
          Follows Tree.observes next linear.tail := Follows.eq_1 _ _ _ ▸ follows
  rcases first with ⟨ended, root⟩ | ⟨action, next, head, move, tail⟩
  · obtain ⟨_, observed, selected⟩ := chosen.heads
    change given.head = .end at root
    rw [root] at selected
    cases selected
    exact .inl ⟨ended, observed⟩
  · obtain ⟨residual, moved, continues⟩ := chosen.back_step move
    exact .inr ⟨action, residual, head, moved, next, continues, tail⟩

end Mpst.Scoped.Local.Async
