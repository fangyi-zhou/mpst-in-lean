import Mpst.Process.Characteristic
import Mpst.Scoped.AsyncAvoidingPruning

namespace Mpst.Process

open Scoped (Branches Term)
open Scoped.Local (Alternative Head)
open Scoped.Local.Async (Prunes Tree)

variable {Role Label SortName : Type} {depth : Nat}

local notation "L" => Scoped.Local Role Label SortName
local notation "Alts" => Branches (Direction × Role) Label SortName
local notation "Alt" => Alternative Label SortName

private def CanAvoid (forbidden : Direction → Role → Prop) (type : L 0) : Prop :=
  ∃ tree, Prunes .send Scoped.Local.observes type tree ∧ tree.Avoids forbidden

private theorem CanAvoid.unfold {forbidden : Direction → Role → Prop} {body : L 1}
    (avoids : CanAvoid forbidden (.mu body)) : CanAvoid forbidden body.unfold := by
  obtain ⟨tree, pruned, safe⟩ := avoids
  obtain ⟨visible, ⟨_, exposes, seen⟩, chosen⟩ := pruned.heads
  cases exposes with
  | unfold head =>
    exact ⟨tree, (Prunes.eq_1 _ _ _ _).mpr ⟨visible, ⟨_, head, seen⟩, chosen⟩, safe⟩

private theorem CanAvoid.choice {forbidden : Direction → Role → Prop} {type : L 0}
    {direction : Direction} {peer : Role} {first : Alt (L 0)} {rest : List (Alt (L 0))}
    (safe : CanAvoid forbidden type)
    (observed : Scoped.Local.observes type (.choice direction peer first rest)) :
    ¬ forbidden direction peer ∧
      match direction with
      | .send => ∃ alt ∈ first :: rest, CanAvoid forbidden alt.next
      | .receive => ∀ alt ∈ first :: rest, CanAvoid forbidden alt.next := by
  obtain ⟨tree, pruned, avoids⟩ := safe
  obtain ⟨_, available, rule⟩ := pruned.heads
  rw [Scoped.Local.observes_functional available observed] at rule
  have allowed := (Tree.Avoids.eq_1 forbidden tree).mp avoids
  generalize tree.head = choices at rule allowed
  cases rule with
  | select includes =>
    obtain ⟨alt, present, _, _, preserves⟩ := includes _ List.mem_cons_self
    exact ⟨allowed.1, alt, present, _, preserves, allowed.2 _ List.mem_cons_self⟩
  | retain other menu =>
    cases direction with
    | send => exact (other rfl).elim
    | receive =>
      refine ⟨allowed.1, ?_⟩
      intro alt present
      obtain ⟨target, chosen, _, _, preserves⟩ := menu.forward alt present
      exact ⟨_, preserves, allowed.2 _ chosen⟩

private theorem alternatives_substitute (sigma : Fin depth → L 0) :
    ∀ rest : Alts depth, (rest.substitute sigma).alternatives =
      rest.alternatives.map (Alternative.map (fun branch => branch.substitute sigma))
  | .nil => rfl
  | .cons _ _ _ rest => by
    simp [Branches.substitute, Branches.alternatives, Alternative.map, alternatives_substitute sigma rest]

private theorem CanAvoid.closed_choice {forbidden : Direction → Role → Prop}
    {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {first : L depth} {rest : Alts depth} {sigma : Fin depth → L 0}
    (avoids : CanAvoid forbidden ((Term.branch (direction, peer) label sorts first rest).substitute sigma)) :
    ¬ forbidden direction peer ∧
      let alternatives := (Branches.cons label sorts first rest).alternatives
      match direction with
      | .send => ∃ alt ∈ alternatives, CanAvoid forbidden (alt.next.substitute sigma)
      | .receive => ∀ alt ∈ alternatives, CanAvoid forbidden (alt.next.substitute sigma) := by
  have visible : Scoped.Local.observes ((Term.branch (direction, peer) label sorts first rest).substitute sigma)
      (.choice direction peer ⟨label, sorts, first.substitute sigma⟩ (rest.substitute sigma).alternatives) :=
    ⟨_, .branch, rfl⟩
  obtain ⟨permitted, choices⟩ := avoids.choice visible
  refine ⟨permitted, ?_⟩
  have menu := alternatives_substitute sigma (.cons label sorts first rest)
  change (⟨label, sorts, first.substitute sigma⟩ :: (rest.substitute sigma).alternatives) = _ at menu
  cases direction with
  | send =>
    obtain ⟨selected, member, holds⟩ := choices
    rw [menu] at member
    obtain ⟨original, prior, rfl⟩ := List.mem_map.mp member
    exact ⟨original, prior, holds⟩
  | receive =>
    dsimp
    intro alt present
    apply choices (Alternative.map (fun branch => branch.substitute sigma) alt)
    rw [menu]
    exact List.mem_map_of_mem present

mutual
  private theorem avoiding_template (forbidden : Direction → Role → Prop) :
      ∀ {depth : Nat} (source : L depth) (sigma : Fin depth → L 0),
        CanAvoid forbidden (source.substitute sigma) →
        ∃ policy, OutputPruning source policy ∧ policy.AllGuards (fun g => ¬ forbidden g.1 g.2)
    | _, .end, _, _ => ⟨.end, .end, trivial⟩
    | _, .var index, _, _ => ⟨.var index, .var, trivial⟩
    | _, .mu body, sigma, safe => by
      have unfolded : CanAvoid forbidden (body.substitute (Scoped.liftSubstitution sigma)).unfold :=
        safe.unfold
      rw [Term.unfold_liftSubstitution] at unfolded
      obtain ⟨policy, pruned, avoids⟩ := avoiding_template forbidden body _ unfolded
      exact ⟨.mu policy, .mu pruned, avoids⟩
    | _, .branch (.send, peer) label sorts first rest, sigma, safe => by
      obtain ⟨permitted, selected, member, continuation⟩ := safe.closed_choice
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨target, pruned, avoids⟩ := avoiding_template forbidden first sigma continuation
        exact ⟨_, .send .here pruned, permitted, avoids, trivial⟩
      · obtain ⟨target, pruned, avoids⟩ := avoiding_selected_template forbidden rest sigma later continuation
        have offered : rest.Selects selected.label selected.sorts selected.next :=
          (Branches.selects_iff_mem rest).mpr (by cases selected; exact later)
        exact ⟨.branch (.send, peer) selected.label selected.sorts target .nil,
          .send (.there offered) pruned, permitted, avoids, trivial⟩
    | _, .branch (.receive, peer) label sorts first rest, sigma, safe => by
      obtain ⟨permitted, retained⟩ := safe.closed_choice
      obtain ⟨target, pruned, avoids⟩ := avoiding_template forbidden first sigma (retained _ List.mem_cons_self)
      obtain ⟨more, prunedMenu, avoidsMenu⟩ := avoiding_menu_template forbidden rest sigma
        (fun alt member => retained alt (List.mem_cons_of_mem _ member))
      exact ⟨_, .receive pruned prunedMenu, permitted, avoids, avoidsMenu⟩

  private theorem avoiding_selected_template (forbidden : Direction → Role → Prop) :
      ∀ {depth : Nat} (rest : Alts depth) (sigma : Fin depth → L 0) {selected : Alt (L depth)},
        selected ∈ rest.alternatives → CanAvoid forbidden (selected.next.substitute sigma) →
        ∃ policy, OutputPruning selected.next policy ∧ policy.AllGuards (fun g => ¬ forbidden g.1 g.2)
    | _, .nil, _, _, member, _ => (List.not_mem_nil member).elim
    | _, .cons _ _ first rest, sigma, _, member, safe => by
      rcases List.mem_cons.mp member with rfl | later
      · exact avoiding_template forbidden first sigma safe
      · exact avoiding_selected_template forbidden rest sigma later safe

  private theorem avoiding_menu_template (forbidden : Direction → Role → Prop) :
      ∀ {depth : Nat} (rest : Alts depth) (sigma : Fin depth → L 0),
        (∀ alt ∈ rest.alternatives, CanAvoid forbidden (alt.next.substitute sigma)) →
        ∃ policy, OutputMenuPruning rest policy ∧ policy.AllGuards (fun g => ¬ forbidden g.1 g.2)
    | _, .nil, _, _ => ⟨.nil, .nil, trivial⟩
    | _, .cons _ _ first rest, sigma, valid => by
      obtain ⟨policy, pruned, avoids⟩ := avoiding_template forbidden first sigma (valid _ List.mem_cons_self)
      obtain ⟨policies, prunedRest, avoidsRest⟩ := avoiding_menu_template forbidden rest sigma
        (fun alt included => valid alt (List.mem_cons_of_mem _ included))
      exact ⟨_, .cons pruned prunedRest, avoids, avoidsRest⟩
end

/-- Uniform action absence in an unfolded output pruning can be implemented
by selecting outputs directly in the original syntax. The selected program
retains the original recursion binding and all input alternatives. -/
theorem OutputPruning.exists_avoiding {source : L 0} {tree : Tree Role Label SortName}
    {forbidden : Direction → Role → Prop}
    (pruned : Prunes .send Scoped.Local.observes source tree) (avoids : tree.Avoids forbidden) :
    ∃ policy, OutputPruning source policy ∧ policy.AllGuards (fun g => ¬ forbidden g.1 g.2) :=
  avoiding_template forbidden source Term.var
    (by rw [Term.substitute_var]; exact ⟨tree, pruned, avoids⟩)

end Mpst.Process
